import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1114 : Forces 15 137 8 [1,0,0,0,0,6,0,4,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0xebaeb25a5054939889e6962882),(2,p 0xebabae52504c839879a4922082),(2,p 0xeaeaaa4a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step3060 : Forces 15 137 10 [1,7,0,0,0,6,0,4,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7592d282a49cc44f34518828c2),(2,p 0x75d5d729282641cc3cd24418820c2),(2,p 0x75755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7514 : Forces 15 137 11 [1,7,9,0,0,6,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e62278c41852082902),(2,p 0x3aeaeb94941320e61e68841842082102),(2,p 0x3abaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step7515 : Forces 15 137 11 [1,7,9,10,0,6,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x3acaea94941120e61a3148)] ?_
  decide +kernel

theorem step7516 : Forces 15 137 11 [1,7,9,0,10,6,0,4,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step7517 : Forces 15 137 11 [1,7,9,0,0,6,10,4,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step16583 : Forces 15 137 12 [1,7,9,0,0,6,0,4,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e62278c41852082902),(2,p 0x1d7572d4914a41320e61e68841842082102),(2,p 0xeaea94a4911ce61a2108)] ?_
  decide +kernel

theorem step16584 : Forces 15 137 12 [1,7,9,11,0,6,0,4,10,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x3adae529229482641cc3462902946),(1,p 0x1d5d7294914a4111ce61a2948)] ?_
  decide +kernel

theorem step16585 : Forces 15 137 12 [1,7,9,0,11,6,0,4,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step16586 : Forces 15 137 12 [1,7,9,0,0,6,11,4,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step16587 : Forces 15 137 12 [1,7,9,0,0,6,0,4,10,11,0,0,3,2] [] Required := by
  refine priced 10002 [(178,p 0xeba72d439691cb41728e62688c41862083102),(591,p 0xeba72d42d6916b41524e62268c41852082902),(237,p 0x3ac96b51320e61a58841842082102),(59,p 0x3a5ad64473986922106),(237,p 0xe96b5911ce61a2108),(59,p 0x3a5ad620e71a2108)] ?_
  decide +kernel

theorem step16588 : Forces 15 137 12 [1,7,9,0,0,6,0,4,10,0,11,0,3,2] [] Required := by
  refine priced 9999 [(230,p 0xe9cc59d39491ca41728e62688c41862083102),(919,p 0xe9cc5972d4916a41324e61e68a41842082102),(345,p 0xe63052941ce71a2108)] ?_
  decide +kernel

theorem step16589 : Forces 15 137 12 [1,7,9,0,0,6,0,4,10,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7518 : Forces 15 137 11 [1,7,9,0,0,6,0,4,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16584⟩, step16585⟩, True.intro⟩, step16586⟩, True.intro⟩, True.intro⟩, step16587⟩, step16588⟩, step16589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7519 : Forces 15 137 11 [1,7,9,0,0,6,0,4,0,10,0,0,3,2] [] Required := by
  refine priced 10002 [(870,p 0x1d74e5a8b96941524e62268c41852082902),(144,p 0x1d74b5a8a94941320e61a58841842082102),(145,p 0x7572d6a2a52504483986922106),(290,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step7520 : Forces 15 137 11 [1,7,9,0,0,6,0,4,0,0,10,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x1d398b3ab96941324e62268c41852082902),(416,p 0x1d398b36b96941324e62268a41842082102),(417,p 0x1d398b32b96941324e62268a41842082102)] ?_
  decide +kernel

theorem step7521 : Forces 15 137 11 [1,7,9,0,0,6,0,4,0,0,0,10,3,2] [] Required := by
  refine priced 10000 [(484,p 0xebab96941324e62268c41852082902),(322,p 0xeb6b94941320e61e68a41842082102),(323,p 0xeaea94941120e61a68841842082102),(968,p 0xbaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step3061 : Forces 15 137 10 [1,7,9,0,0,6,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7515⟩, step7516⟩, True.intro⟩, step7517⟩, True.intro⟩, step7518⟩, step7519⟩, step7520⟩, step7521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3062 : Forces 15 137 10 [1,7,0,9,0,6,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(93,p 0x3aebae9c941728e626414834618830c2),(92,p 0x3aebae98941528e626414834618830c2),(93,p 0x3aebac96941528e622414834618830c2),(92,p 0x3aebac96941528e622414834518828c2),(186,p 0x3aebab96941524e622414834518828c2),(648,p 0x3aeaea94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step3063 : Forces 15 137 10 [1,7,0,0,9,6,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(211,p 0x3aebae98941528e612729134618830c2),(71,p 0x3aebac96941524e612729134618830c2),(211,p 0x3aebab96941524e612728d34518828c2),(282,p 0x3aebab96941524e610728d34518828c2),(211,p 0x3aeaea94941120e60e728d24318818c2),(141,p 0x1d5d54c94a088e73091c318818c2),(141,p 0x75755325281073891c318818c2)] ?_
  decide +kernel

theorem step3064 : Forces 15 137 10 [1,7,0,0,0,6,9,4,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x3aebab96940a49c524c44f2c518828c2),(238,p 0x3aebab96940a49c4a4c44f2c518828c2),(238,p 0x3aeaea94940949c4a4c44d24418820c2),(238,p 0x1d75754a4a04a4e3cb24418820c2),(239,p 0xeaeba64a503491c318818c2)] ?_
  decide +kernel

theorem step3065 : Forces 15 137 10 [1,7,0,0,0,6,0,4,9,0,0,0,3,2] [] Required := by
  refine priced 100 [(3,p 0x3aeba729239482a51cc4d134618830c2),(1,p 0x3aeba729231482a51cc4d134618830c2),(6,p 0x3aeae5a9229482649cc3cd2c418820c2),(2,p 0x1d5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step7522 : Forces 15 137 11 [1,7,0,0,0,6,0,4,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7523 : Forces 15 137 11 [1,7,10,0,0,6,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(870,p 0x1d74e5a8b96941524e62268c41852082902),(144,p 0x1d74b5a8a94941320e61a58841842082102),(145,p 0x7572d6a2a52504483986922106),(290,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step7524 : Forces 15 137 11 [1,7,0,10,0,6,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x1d74e5a8e98941528e626414834618830c2),(1,p 0x1d74e5a8c96941528e622414834618830c2),(1,p 0x1d74e5a8b96941528e622394834418820c2),(2,p 0x1d74b5a8a94941320e61a314824418820c2),(1,p 0x1d74b5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step7525 : Forces 15 137 11 [1,7,0,0,10,6,0,4,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(153,p 0x1d74e5a8e98941528e612729134618830c2),(122,p 0x1d74e5a8c96941528e612729134618830c2),(459,p 0x1d74e5a8b96941524e610728d34518828c2),(183,p 0x1d74e5a8b94941324e610728d2c418820c2),(276,p 0x3a5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step7526 : Forces 15 137 11 [1,7,0,0,0,6,10,4,0,9,0,0,3,2] [] Required := by
  refine priced 10001 [(638,p 0x1d74e5a8b96940a49c524c44f34518828c2),(213,p 0x1d74e5a8b96940a49c4a4c44d2c418820c2),(213,p 0xeba5ad454a4a04a4e3cb24418820c2),(213,p 0x7572d6a2a4a5034924318818c2)] ?_
  decide +kernel

theorem step7527 : Forces 15 137 11 [1,7,0,0,0,6,0,4,10,9,0,0,3,2] [] Required := by
  refine priced 10001 [(86,p 0x1d74e5a872d239682e59cc5513c618830c2),(288,p 0x1d74e5a872d239682e51cc4d134618830c2),(172,p 0x1d74e5a872d235682a51cc4d134618830c2),(316,p 0x7572d6a2641cc34b24418820c2),(345,p 0x74b5ac41ce34924318818c2)] ?_
  decide +kernel

theorem step7528 : Forces 15 137 11 [1,7,0,0,0,6,0,4,0,9,10,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1d398b1cc5192d282e51cc44f34618830c2),(263,p 0x1d398b1cc5192d282a49cc44f34518828c2),(527,p 0x1d398b1cc5172d282649cc44d2c418820c2)] ?_
  decide +kernel

theorem step16590 : Forces 15 137 12 [1,7,0,0,0,6,0,4,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step28263 : Forces 15 137 13 [1,7,11,0,0,6,0,4,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e62278c41852082902),(2,p 0x74b5a8b94941320e61e68841842082102),(2,p 0xb5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step28264 : Forces 15 137 13 [1,7,11,12,0,6,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x74c5a8a94941120e61a3148),(1667,p 0x64b5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step28265 : Forces 15 137 13 [1,7,11,0,12,6,0,4,0,9,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step28266 : Forces 15 137 13 [1,7,11,0,0,6,12,4,0,9,0,10,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step28267 : Forces 15 137 13 [1,7,11,0,0,6,0,4,12,9,0,10,3,2] [] Required := by
  refine priced 10000 [(323,p 0x1d396a16b49320e61e68841842082102),(967,p 0xe96b51120e61a68841842082102),(968,p 0x16b5911ce61a2108),(1290,p 0x5ad61ce71a2108)] ?_
  decide +kernel

theorem step28268 : Forces 15 137 13 [1,7,11,0,0,6,0,4,0,9,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e62278c41852082902),(2,p 0xb94941320e61e68841842082102),(2,p 0xa9294111ce61a2108)] ?_
  decide +kernel

theorem step16591 : Forces 15 137 12 [1,7,11,0,0,6,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step28263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28264⟩, step28265⟩, True.intro⟩, step28266⟩, True.intro⟩, step28267⟩, True.intro⟩, step28268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16592 : Forces 15 137 12 [1,7,0,11,0,6,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 9996 [(370,p 0x74e5a8e98941528e626414834618830c2),(186,p 0x74c5a8a94941320e61e314824418820c2),(555,p 0x74b5a8a94941320e61e314824418820c2),(185,p 0x74b5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step28269 : Forces 15 137 13 [1,7,0,0,11,6,0,4,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step28270 : Forces 15 137 13 [1,7,12,0,11,6,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 9999 [(952,p 0x3a72d45cb4a0a92730839468c41852082902),(477,p 0x2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step28271 : Forces 15 137 13 [1,7,0,12,11,6,0,4,0,9,0,10,3,2] [] Required := by
  refine priced 10002 [(225,p 0x3a72d474c4a0a94730939441c834618830c2),(674,p 0x3a72d45cb4a0a92730839439c834518828c2),(112,p 0x16b59529282239cc24318818c2),(113,p 0x94a418c6)] ?_
  decide +kernel

theorem step28272 : Forces 15 137 13 [1,7,0,0,11,6,12,4,0,9,0,10,3,2] [] Required := by
  refine priced 9998 [(259,p 0x3a72d45cb4a0524e292612929134518828c2),(172,p 0x1d396a2e5a50292712930d2c518828c2),(431,p 0x1d396a2e5250292712930d2c518828c2),(172,p 0x1d396a2e5250292712930d2c418820c2),(259,p 0xb5aca9294091c318818c2)] ?_
  decide +kernel

theorem step28273 : Forces 15 137 13 [1,7,0,0,11,6,0,4,12,9,0,10,3,2] [] Required := by
  refine priced 10003 [(513,p 0x3a72d439691cb41728e612729134618830c2),(256,p 0xb5ac88e73091c318818c2),(1026,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step28274 : Forces 15 137 13 [1,7,0,0,11,6,0,4,0,9,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step16593 : Forces 15 137 12 [1,7,0,0,11,6,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step28269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28270⟩, step28271⟩, True.intro⟩, True.intro⟩, step28272⟩, True.intro⟩, step28273⟩, True.intro⟩, step28274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16594 : Forces 15 137 12 [1,7,0,0,0,6,11,4,0,9,0,10,3,2] [] Required := by
  refine collision 6 8 11 14 15 ?_
  decide +kernel

theorem step16595 : Forces 15 137 12 [1,7,0,0,0,6,0,4,11,9,0,10,3,2] [] Required := by
  refine collision 7 9 11 14 15 ?_
  decide +kernel

theorem step16596 : Forces 15 137 12 [1,7,0,0,0,6,0,4,0,9,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7529 : Forces 15 137 11 [1,7,0,0,0,6,0,4,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step16590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16591⟩, step16592⟩, step16593⟩, True.intro⟩, step16594⟩, True.intro⟩, step16595⟩, True.intro⟩, step16596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3066 : Forces 15 137 10 [1,7,0,0,0,6,0,4,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step7522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7523⟩, step7524⟩, step7525⟩, True.intro⟩, step7526⟩, True.intro⟩, step7527⟩, True.intro⟩, step7528⟩, step7529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3067 : Forces 15 137 10 [1,7,0,0,0,6,0,4,0,0,9,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x3a73167572d282649cc44d34518828c2),(625,p 0x3a73166d72d282649cc44d2c418820c2),(208,p 0x3a73165d72d282649cc44d2c418820c2)] ?_
  decide +kernel

theorem step7530 : Forces 15 137 11 [1,7,0,0,0,6,0,4,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7531 : Forces 15 137 11 [1,7,10,0,0,6,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 10000 [(484,p 0xebab96941324e62268c41852082902),(322,p 0xeb6b94941320e61e68a41842082102),(323,p 0xeaea94941120e61a68841842082102),(968,p 0xbaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step7532 : Forces 15 137 11 [1,7,0,10,0,6,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 10000 [(290,p 0xebae98941528e626414834618830c2),(72,p 0xebab96941528e622414834518828c2),(145,p 0xebab96941524e622414834518828c2),(145,p 0xeb2a94941320e61e314824418820c2),(580,p 0xeaea94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step7533 : Forces 15 137 11 [1,7,0,0,10,6,0,4,0,0,0,9,3,2] [] Required := by
  refine priced 9998 [(419,p 0xebae98941528e612729134618830c2),(120,p 0xebab94941324e610728d34518828c2),(239,p 0xebaa94941324e610728d2c418820c2),(120,p 0xeb2a94941320e610728d2c418820c2),(419,p 0x1755325281073891c318818c2)] ?_
  decide +kernel

theorem step7534 : Forces 15 137 11 [1,7,0,0,0,6,10,4,0,0,0,9,3,2] [] Required := by
  refine collision 6 8 11 14 14 ?_
  decide +kernel

theorem step7535 : Forces 15 137 11 [1,7,0,0,0,6,0,4,10,0,0,9,3,2] [] Required := by
  refine collision 7 9 11 14 14 ?_
  decide +kernel

theorem step16597 : Forces 15 137 12 [1,7,0,0,0,6,0,4,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step16598 : Forces 15 137 12 [1,7,11,0,0,6,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 9998 [(588,p 0x74e5a8b96941524e62268c41852082902),(588,p 0x74b5a8a94941120e61a58841842082102),(1177,p 0x2d6b264a5020e71a2108)] ?_
  decide +kernel

theorem step16599 : Forces 15 137 12 [1,7,0,11,0,6,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 9996 [(370,p 0x74e5a8e98941528e626414834618830c2),(186,p 0x74c5a8a94941320e61e314824418820c2),(555,p 0x74b5a8a94941320e61e314824418820c2),(185,p 0x74b5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step16600 : Forces 15 137 12 [1,7,0,0,11,6,0,4,0,10,0,9,3,2] [] Required := by
  refine priced 10005 [(455,p 0x74e5a8e98941528e612729134618830c2),(454,p 0x74d5a8a94941320e610728d2c418820c2),(455,p 0x16b59325281073891c318818c2)] ?_
  decide +kernel

theorem step16601 : Forces 15 137 12 [1,7,0,0,0,6,11,4,0,10,0,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x74e5a8b94940a49c4a4c44d24418820c2),(1,p 0x5ad64c94a059218c6),(3,p 0x59218c6)] ?_
  decide +kernel

theorem step16602 : Forces 15 137 12 [1,7,0,0,0,6,0,4,11,10,0,9,3,2] [] Required := by
  refine priced 10000 [(450,p 0x74e5a872d239682a51cc4d134618830c2),(181,p 0x3a72d42d692649cc3cd24418820c2),(540,p 0x2d6b2239cc3491c318818c2),(631,p 0x2d6b1e39cc3491c318818c2),(1441,p 0x2108)] ?_
  decide +kernel

theorem step16603 : Forces 15 137 12 [1,7,0,0,0,6,0,4,0,10,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7536 : Forces 15 137 11 [1,7,0,0,0,6,0,4,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step16597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16598⟩, step16599⟩, step16600⟩, True.intro⟩, step16601⟩, True.intro⟩, step16602⟩, True.intro⟩, step16603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7537 : Forces 15 137 11 [1,7,0,0,0,6,0,4,0,0,10,9,3,2] [] Required := by
  refine priced 9996 [(120,p 0x75d39282a49cc4d134618830c2),(723,p 0x6d729282641cc3cd24418820c2),(603,p 0x5d525282241cc34d24318818c2),(602,p 0x5d325282239cc34b1c318818c2),(362,p 0x132528162108)] ?_
  decide +kernel

theorem step3068 : Forces 15 137 10 [1,7,0,0,0,6,0,4,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step7530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7531⟩, step7532⟩, step7533⟩, True.intro⟩, step7534⟩, True.intro⟩, step7535⟩, step7536⟩, step7537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1667 : Forces 15 137 9 [1,7,0,0,0,6,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step3060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3061⟩, step3062⟩, step3063⟩, True.intro⟩, step3064⟩, True.intro⟩, step3065⟩, step3066⟩, step3067⟩, step3068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1115 : Forces 15 137 8 [1,7,0,0,0,6,0,4,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step1667
  decide +kernel

theorem step1116 : Forces 15 137 8 [1,0,7,0,0,6,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(737,p 0x75d7572d282a49cc44d1883162882),(210,p 0x75d6572d282649cc44d1483122082),(106,p 0x75d5d529282641cc34b1083122082),(210,p 0x75755525282239cc34910830e1882),(105,p 0x1d5d55494a088e730d10840e1882),(106,p 0x757553252810738d10840e1882)] ?_
  decide +kernel

theorem step1117 : Forces 15 137 8 [1,0,0,7,0,6,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(247,p 0x75d75d31282a51cc4c829069a3082),(154,p 0x75d7572d282a51cc44829069a3082),(93,p 0x75d75729282a51cc4472906922082),(139,p 0x75d65729282649cc3c62904922082),(123,p 0x75d65729282641cc3c62904922082),(77,p 0x75d5d729282641cc3c62904922082),(139,p 0x75d5d529282641cc3462904922082),(124,p 0x75d5d529282241cc3462904922082),(139,p 0x75b5d529282241cc3462904922082)] ?_
  decide +kernel

theorem step1118 : Forces 15 137 8 [1,0,0,0,7,6,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x75d7592d282a49cc24e51e6962882),(435,p 0x75d7592d282a49cc20e51e6962882),(434,p 0xeaeaa64a5020e71238e1882)] ?_
  decide +kernel

theorem step1119 : Forces 15 137 8 [1,0,0,0,0,6,7,4,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(20,p 0x75d75d392818938b498aa27962882),(144,p 0x75d7572d2816938a49889e5962882),(457,p 0x75d757292814938949889e5962882),(144,p 0x75d757292814938949889a5962882),(211,p 0x75d5d529281493894988965922082),(212,p 0x3aeaea94940a49c7964922082),(109,p 0x3acaea92940949c69238e1882)] ?_
  decide +kernel

theorem step1120 : Forces 15 137 8 [1,0,0,0,0,6,0,4,7,0,0,0,3,2] [] Required := by
  refine priced 10001 [(223,p 0x75d74e52472905ca3989a269a3082),(168,p 0x75d74d5245a9054939899a6962882),(56,p 0x75d64b5245a9054939899a5962882),(559,p 0x75d5cb52452904c939879a5922082),(55,p 0x1d655294914a40939c69648e1882),(168,p 0xeaea94a48839c69648e1882),(112,p 0xeaea94a48839c59238e1882),(112,p 0x14a50a1082)] ?_
  decide +kernel

theorem step1121 : Forces 15 137 8 [1,0,0,0,0,6,0,4,0,7,0,0,3,2] [] Required := by
  refine priced 9998 [(249,p 0x75d396a325a5054a39889e6962882),(534,p 0x75d396a2e5a5054939889a6962882),(142,p 0x75d396a2e5a5054939889a5922082),(249,p 0x7572d6a2a525044839869648e1882),(178,p 0x398c12948739c59238a1082),(143,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1122 : Forces 15 137 8 [1,0,0,0,0,6,0,4,0,0,7,0,3,2] [] Required := by
  refine priced 10001 [(137,p 0x74e62ceb25a5054939899e6962882),(171,p 0x74e62ceae5a5054939899a6962882),(137,p 0x74e62ceae5a5054939889a6962882),(137,p 0x74e62ceae5a504c939889a6962882),(34,p 0x74e62ceae5a504c939889a5922082),(309,p 0x74e62cdae5a504c939889a5922082),(68,p 0x74e62cbae52504c839879a5922082),(103,p 0x74e62cbae52504c839879a4922082),(68,p 0x74e62cbaa52504c83986964922082),(69,p 0x74e62cbaa52504c839869648e1882)] ?_
  decide +kernel

theorem step1123 : Forces 15 137 8 [1,0,0,0,0,6,0,4,0,0,0,7,3,2] [] Required := by
  refine priced 10002 [(197,p 0x3aeba6a5054a3989a269a3082),(109,p 0x3aeaa52504c939889a5922082),(329,p 0x3aeaa52504c839889a5922082),(109,p 0x3acaa52504c839889a4922082),(416,p 0x3acaa52504c839869a4922082),(131,p 0x32aaa525044839869648e1882),(131,p 0x2eaaa4a5044739869238e1882),(504,p 0x2a992940739c69238a1082)] ?_
  decide +kernel

theorem step577 : Forces 15 137 7 [1,0,0,0,0,6,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1115⟩, step1116⟩, step1117⟩, step1118⟩, True.intro⟩, step1119⟩, True.intro⟩, step1120⟩, step1121⟩, step1122⟩, step1123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step578 : Forces 15 137 7 [1,0,0,0,0,0,6,4,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(20,p 0xebaeba725031272eaa27962882),(144,p 0xebaeae5a502d272a89e5962882),(457,p 0xebaeae525029272689e5962882),(144,p 0xebaeae525029272689a5962882),(211,p 0xebabaa52502927268965922082),(212,p 0xebabaa52502927227964922082),(109,p 0xeb2baa4a5025272269238e1882)] ?_
  decide +kernel

theorem step579 : Forces 15 137 7 [1,0,0,0,0,0,0,4,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(328,p 0xebae9ca48e520baa9a269a3082),(131,p 0xebac96a48b520aa689a5962882),(295,p 0xebab96a48a5209a689a5922082),(295,p 0xebab94a48a5209a26965922082),(131,p 0xeaea94a48a52099a69648e1882),(230,p 0x631834529438a1082),(33,p 0x14a50a1082)] ?_
  decide +kernel

theorem step580 : Forces 15 137 7 [1,0,0,0,0,0,0,4,0,6,0,0,3,2] [] Required := by
  refine priced 9998 [(249,p 0xeba72d464b4a0aaa89e6962882),(534,p 0xeba72d45cb4a0aa689a6962882),(142,p 0xeba72d45cb4a0aa689a5922082),(249,p 0xeae5ad454a4a08a269648e1882),(178,p 0x1cc6094a479a59238a1082),(143,p 0x631818c60a1082)] ?_
  decide +kernel

theorem step581 : Forces 15 137 7 [1,0,0,0,0,0,0,4,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(137,p 0xe9cc59d64b4a0aa699e6962882),(171,p 0xe9cc59d5cb4a0aa699a6962882),(137,p 0xe9cc59d5cb4a0aa689a6962882),(137,p 0xe9cc59d5cb4a09a689a6962882),(34,p 0xe9cc59d5cb4a09a689a5922082),(309,p 0xe9cc59b5cb4a09a689a5922082),(68,p 0xe9cc5975ca4a09a279a5922082),(103,p 0xe9cc5975ca4a09a279a4922082),(68,p 0xe9cc59754a4a09a26964922082),(69,p 0xe9cc59754a4a09a269648e1882)] ?_
  decide +kernel

theorem step582 : Forces 15 137 7 [1,0,0,0,0,0,0,4,0,0,0,6,3,2] [] Required := by
  refine priced 9999 [(161,p 0x75d74e4a0aaa9a269a3082),(54,p 0x75d64b4a0aa689e6962882),(121,p 0x75d54a4a09a289a5922082),(551,p 0x75b54a4a09a289a5922082),(121,p 0x75b54a4a09a279a5922082),(188,p 0x65554a4a089a69648e1882),(14,p 0x5d54c94a089a69238a1082),(766,p 0x5d54c94a089a59238a1082),(201,p 0x1525291a59238a1082),(54,p 0x2a4a5218c61238a1082),(188,p 0xa92948631838a1082)] ?_
  decide +kernel

theorem step583 : Forces 15 137 7 [1,0,0,0,0,0,0,0,4,0,0,0,3,2] [6] Required := by
  refine priced 58 [(4,p 0x1d75d31492eaa689e6962882),(2,p 0x1d7572d492a9a279a4922082),(2,p 0x1d5d529492689e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1668 : Forces 15 137 9 [1,6,0,0,0,0,0,0,4,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0xebae98a49755344f34518828c2),(2,p 0xebab96a4954d13cd24418820c2),(2,p 0xeaea94a49344f3491c318818c2)] ?_
  decide +kernel

end Pure15L137
