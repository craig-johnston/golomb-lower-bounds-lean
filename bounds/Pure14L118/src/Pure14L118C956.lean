import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11805 : Forces 14 118 9 [1,0,0,0,6,0,0,7,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055320c51e6962882),(2,p 0x1b356a2a52504d11cc51a4922082),(2,p 0x356b264a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step41040 : Forces 14 118 11 [1,8,0,0,6,0,0,7,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step79068 : Forces 14 118 12 [1,8,10,0,6,0,0,7,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step79069 : Forces 14 118 12 [1,8,10,11,6,0,0,7,0,4,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step127402 : Forces 14 118 13 [1,8,10,0,6,11,0,7,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127403 : Forces 14 118 13 [1,8,10,12,6,11,0,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step127404 : Forces 14 118 13 [1,8,10,0,6,11,12,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step127405 : Forces 14 118 13 [1,8,10,0,6,11,0,7,12,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step127406 : Forces 14 118 13 [1,8,10,0,6,11,0,7,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step79070 : Forces 14 118 12 [1,8,10,0,6,11,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127403⟩, True.intro⟩, True.intro⟩, step127404⟩, True.intro⟩, step127405⟩, True.intro⟩, step127406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79071 : Forces 14 118 12 [1,8,10,0,6,0,11,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step79072 : Forces 14 118 12 [1,8,10,0,6,0,0,7,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step79073 : Forces 14 118 12 [1,8,10,0,6,0,0,7,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step41041 : Forces 14 118 11 [1,8,10,0,6,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79069⟩, True.intro⟩, step79070⟩, step79071⟩, True.intro⟩, step79072⟩, True.intro⟩, step79073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41042 : Forces 14 118 11 [1,8,0,10,6,0,0,7,0,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d969415448314398834518828c2),(527,p 0x6cd5a8d94941544831439882c518828c2),(526,p 0x1e318c)] ?_
  decide +kernel

theorem step79074 : Forces 14 118 12 [1,8,0,0,6,10,0,7,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step127407 : Forces 14 118 13 [1,8,11,0,6,10,0,7,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127408 : Forces 14 118 13 [1,8,11,12,6,10,0,7,0,4,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2e525054839841ca),(1,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step127409 : Forces 14 118 13 [1,8,11,0,6,10,12,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step127410 : Forces 14 118 13 [1,8,11,0,6,10,0,7,12,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step127411 : Forces 14 118 13 [1,8,11,0,6,10,0,7,0,4,12,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step79075 : Forces 14 118 12 [1,8,11,0,6,10,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127408⟩, True.intro⟩, True.intro⟩, step127409⟩, True.intro⟩, step127410⟩, True.intro⟩, step127411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79076 : Forces 14 118 12 [1,8,0,11,6,10,0,7,0,4,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x366ad46cd4a0a94730839441c834618830c2),(313,p 0x366ad46cd4a0a92730839441c834518828c2),(521,p 0x1b356a2a52504c839841ca2c418820c2),(104,p 0xd9ab51529282241cc2c418820c2)] ?_
  decide +kernel

theorem step79077 : Forces 14 118 12 [1,8,0,0,6,10,11,7,0,4,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x366ad46cd4a05a4e29261492913c618830c2),(2,p 0x6cd5a8a94940d2c318818c2)] ?_
  decide +kernel

theorem step79078 : Forces 14 118 12 [1,8,0,0,6,10,0,7,11,4,0,3,2] [] Required := by
  refine priced 10006 [(234,p 0x366ad435691ab41528e614728f34518828c2),(79,p 0x366ad435691ab41524e610728f34518828c2),(546,p 0x366ad4356916b41524e610728f34518828c2),(79,p 0x366ad4356916b41524e610728d2c418820c2)] ?_
  decide +kernel

theorem step79079 : Forces 14 118 12 [1,8,0,0,6,10,0,7,0,4,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step41043 : Forces 14 118 11 [1,8,0,0,6,10,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79075⟩, step79076⟩, True.intro⟩, True.intro⟩, step79077⟩, True.intro⟩, step79078⟩, True.intro⟩, step79079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79080 : Forces 14 118 12 [1,8,0,0,6,0,10,7,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step127412 : Forces 14 118 13 [1,8,11,0,6,0,10,7,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127413 : Forces 14 118 13 [1,8,11,12,6,0,10,7,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46ca4a0524e4483143988),(1,p 0x366ad45ca4a0524e4483143988)] ?_
  decide +kernel

theorem step158101 : Forces 14 118 14 [1,8,11,0,6,12,10,7,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158102 : Forces 14 118 14 [1,8,11,13,6,12,10,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step158103 : Forces 14 118 14 [1,8,11,0,6,12,10,7,13,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step158104 : Forces 14 118 14 [1,8,11,0,6,12,10,7,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step127414 : Forces 14 118 13 [1,8,11,0,6,12,10,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158103⟩, True.intro⟩, step158104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127415 : Forces 14 118 13 [1,8,11,0,6,0,10,7,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step127416 : Forces 14 118 13 [1,8,11,0,6,0,10,7,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step79081 : Forces 14 118 12 [1,8,11,0,6,0,10,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127413⟩, True.intro⟩, step127414⟩, True.intro⟩, True.intro⟩, step127415⟩, True.intro⟩, step127416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79082 : Forces 14 118 12 [1,8,0,11,6,0,10,7,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step79083 : Forces 14 118 12 [1,8,0,0,6,11,10,7,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step79084 : Forces 14 118 12 [1,8,0,0,6,0,10,7,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a0a92628f34518828c2),(454,p 0x1b356a1ab48b5a0990628f34518828c2)] ?_
  decide +kernel

theorem step79085 : Forces 14 118 12 [1,8,0,0,6,0,10,7,0,4,11,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd94940a49c88e628d2c518828c2),(1250,p 0x5494a078c628b24318818c2),(1250,p 0x14948f18c51618c6)] ?_
  decide +kernel

theorem step41044 : Forces 14 118 11 [1,8,0,0,6,0,10,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79081⟩, step79082⟩, True.intro⟩, step79083⟩, True.intro⟩, True.intro⟩, step79084⟩, True.intro⟩, step79085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41045 : Forces 14 118 11 [1,8,0,0,6,0,0,7,10,4,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step41046 : Forces 14 118 11 [1,8,0,0,6,0,0,7,0,4,10,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1b35282a990629134518828c2),(714,p 0x1525282288c628b24318818c2),(358,p 0x1525282278c628b24318818c2),(714,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21961 : Forces 14 118 10 [1,8,0,0,6,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41041⟩, step41042⟩, True.intro⟩, step41043⟩, step41044⟩, True.intro⟩, step41045⟩, True.intro⟩, step41046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11806 : Forces 14 118 9 [1,8,0,0,6,0,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21961
  decide +kernel

theorem step21962 : Forces 14 118 10 [1,0,8,0,6,0,0,7,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step79086 : Forces 14 118 12 [1,9,8,0,6,0,0,7,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step79087 : Forces 14 118 12 [1,9,8,11,6,0,0,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step79088 : Forces 14 118 12 [1,9,8,0,6,11,0,7,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step79089 : Forces 14 118 12 [1,9,8,0,6,0,11,7,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step79090 : Forces 14 118 12 [1,9,8,0,6,0,0,7,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step79091 : Forces 14 118 12 [1,9,8,0,6,0,0,7,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step41047 : Forces 14 118 11 [1,9,8,0,6,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79087⟩, True.intro⟩, step79088⟩, step79089⟩, True.intro⟩, step79090⟩, True.intro⟩, step79091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21963 : Forces 14 118 10 [1,9,8,0,6,0,0,7,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41047
  decide +kernel

theorem step21964 : Forces 14 118 10 [1,0,8,9,6,0,0,7,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21965 : Forces 14 118 10 [1,0,8,0,6,9,0,7,0,4,0,3,2] [] Required := by
  refine priced 10000 [(326,p 0x6cd5a8d9a941528e61272911c831a3082),(217,p 0x6cd5a8d96941524e610728d1883162882),(109,p 0x6cd5a8a94941320e610728d1483122082),(544,p 0x6cd5a8a94941120e60e728b14830e1882)] ?_
  decide +kernel

theorem step21966 : Forces 14 118 10 [1,0,8,0,6,0,9,7,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d1483122082)] ?_
  decide +kernel

theorem step21967 : Forces 14 118 10 [1,0,8,0,6,0,0,7,9,4,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x6cd5a86ad22d682a990628f1883162882),(217,p 0xd5ac89e318a10840e1882)] ?_
  decide +kernel

theorem step21968 : Forces 14 118 10 [1,0,8,0,6,0,0,7,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f1883162882),(2,p 0x1529282688e628d1083122082),(2,p 0x4c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11807 : Forces 14 118 9 [1,0,8,0,6,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21963⟩, True.intro⟩, step21964⟩, True.intro⟩, step21965⟩, step21966⟩, True.intro⟩, step21967⟩, True.intro⟩, step21968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11808 : Forces 14 118 9 [1,0,0,8,6,0,0,7,0,4,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab51b2d282a99062883106962882),(2,p 0xd9ab51b2d282a99062873106962882),(1,p 0xd9ab51929282689062873106962882)] ?_
  decide +kernel

theorem step11809 : Forces 14 118 9 [1,0,0,0,6,8,0,7,0,4,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step11810 : Forces 14 118 9 [1,0,0,0,6,0,8,7,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step11811 : Forces 14 118 9 [1,0,0,0,6,0,0,7,8,4,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ab50d5a45ad055320c51e6962882),(217,p 0x6ad644f18c51238e1882)] ?_
  decide +kernel

theorem step11812 : Forces 14 118 9 [1,0,0,0,6,0,0,7,0,4,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x365a5055320c51e6962882),(2,p 0x2a52504d11cc51a4922082),(2,p 0x264a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4963 : Forces 14 118 8 [1,0,0,0,6,0,0,7,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11806⟩, step11807⟩, step11808⟩, True.intro⟩, step11809⟩, step11810⟩, True.intro⟩, step11811⟩, True.intro⟩, step11812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4964 : Forces 14 118 8 [1,0,0,0,6,0,0,0,7,4,0,3,2] [] Required := by
  refine priced 10003 [(64,p 0x1b356a1ab49b55524c51e6962882),(658,p 0x1b356a1ab49755320c51e6962882),(64,p 0x1b356a1ab49755320c51a6962882),(191,p 0x1b356a1ab49555320c51a5922082),(42,p 0x1b356a16b49544f1cc51638e1882),(191,p 0xf34631438a1082)] ?_
  decide +kernel

theorem step4965 : Forces 14 118 8 [1,0,0,0,6,0,0,0,0,4,7,3,2] [] Required := by
  refine priced 58 [(4,p 0x6d755320c51e6962882),(2,p 0x5554d11cc51a4922082),(2,p 0x4d344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4966 : Forces 14 118 8 [1,0,0,0,0,6,0,0,0,4,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d754939889e6962882),(2,p 0x366ad45554c839879a4922082),(2,p 0x6ad64d344739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
