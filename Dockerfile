# TransitIQ NJT bus demo - Hugging Face Space (Docker)
FROM python:3.11-slim

# Hugging Face runs Spaces as user 1000
RUN useradd -m -u 1000 user
USER user
ENV HOME=/home/user \
    PATH=/home/user/.local/bin:$PATH \
    PYTHONUNBUFFERED=1 \
    HOST=0.0.0.0 \
    PORT=7860 \
    NJT_PROD=1
WORKDIR $HOME/app

COPY --chown=user requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt
COPY --chown=user njt_pabt_map.py .

EXPOSE 7860
# NJT_USER, NJT_PASS and APP_KEY come from the Space's secrets
CMD ["python", "njt_pabt_map.py"]
