import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11864 : Forces 14 118 9 [1,0,7,0,0,0,0,6,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f1883162882),(2,p 0x1b356a2a52504d13cd1083122082),(2,p 0xd5ac99294113cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step41165 : Forces 14 118 11 [1,8,7,0,0,0,0,6,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step41166 : Forces 14 118 11 [1,8,7,10,0,0,0,6,0,4,0,3,2] [] Required := by
  refine priced 9998 [(1111,p 0x6cd5a8b94941544f18a40a51852882942),(370,p 0xd9ab51529282689a2948),(371,p 0x25291e318c)] ?_
  decide +kernel

theorem step79320 : Forces 14 118 12 [1,8,7,0,10,0,0,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step79321 : Forces 14 118 12 [1,8,7,11,10,0,0,6,0,4,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step127617 : Forces 14 118 13 [1,8,7,0,10,11,0,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127618 : Forces 14 118 13 [1,8,7,12,10,11,0,6,0,4,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2e525054839841ca),(1,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step158153 : Forces 14 118 14 [1,8,7,0,10,11,12,6,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158154 : Forces 14 118 14 [1,8,7,13,10,11,12,6,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step158155 : Forces 14 118 14 [1,8,7,0,10,11,12,6,13,4,0,3,2] [] Required := by
  refine collision 5 7 7 10 23 ?_
  decide +kernel

theorem step158156 : Forces 14 118 14 [1,8,7,0,10,11,12,6,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step127619 : Forces 14 118 13 [1,8,7,0,10,11,12,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158155⟩, True.intro⟩, step158156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127620 : Forces 14 118 13 [1,8,7,0,10,11,0,6,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127621 : Forces 14 118 13 [1,8,7,0,10,11,0,6,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step79322 : Forces 14 118 12 [1,8,7,0,10,11,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127618⟩, True.intro⟩, True.intro⟩, step127619⟩, True.intro⟩, step127620⟩, True.intro⟩, step127621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79323 : Forces 14 118 12 [1,8,7,0,10,0,11,6,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44731458a41842082102)] ?_
  decide +kernel

theorem step79324 : Forces 14 118 12 [1,8,7,0,10,0,0,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step79325 : Forces 14 118 12 [1,8,7,0,10,0,0,6,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step41167 : Forces 14 118 11 [1,8,7,0,10,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79321⟩, True.intro⟩, step79322⟩, step79323⟩, True.intro⟩, step79324⟩, True.intro⟩, step79325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79326 : Forces 14 118 12 [1,8,7,0,0,10,0,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step79327 : Forces 14 118 12 [1,8,7,11,0,10,0,6,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step127622 : Forces 14 118 13 [1,8,7,0,11,10,0,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127623 : Forces 14 118 13 [1,8,7,12,11,10,0,6,0,4,0,3,2] [] Required := by
  refine priced 33 [(2,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2e525054839841ca),(1,p 0x1b356a2a525044839839ca)] ?_
  decide +kernel

theorem step158157 : Forces 14 118 14 [1,8,7,0,11,10,12,6,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158158 : Forces 14 118 14 [1,8,7,13,11,10,12,6,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step158159 : Forces 14 118 14 [1,8,7,0,11,10,12,6,13,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a078c41852082902),(454,p 0x1b356a1ab48b5a078c41852082902)] ?_
  decide +kernel

theorem step158160 : Forces 14 118 14 [1,8,7,0,11,10,12,6,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step127624 : Forces 14 118 13 [1,8,7,0,11,10,12,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158159⟩, True.intro⟩, step158160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127625 : Forces 14 118 13 [1,8,7,0,11,10,0,6,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step127626 : Forces 14 118 13 [1,8,7,0,11,10,0,6,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step79328 : Forces 14 118 12 [1,8,7,0,11,10,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127623⟩, True.intro⟩, True.intro⟩, step127624⟩, True.intro⟩, step127625⟩, True.intro⟩, step127626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79329 : Forces 14 118 12 [1,8,7,0,0,10,11,6,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a525029271e58a41842082102)] ?_
  decide +kernel

theorem step79330 : Forces 14 118 12 [1,8,7,0,0,10,0,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step79331 : Forces 14 118 12 [1,8,7,0,0,10,0,6,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step41168 : Forces 14 118 11 [1,8,7,0,0,10,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79327⟩, step79328⟩, True.intro⟩, step79329⟩, True.intro⟩, step79330⟩, True.intro⟩, step79331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41169 : Forces 14 118 11 [1,8,7,0,0,0,10,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step41170 : Forces 14 118 11 [1,8,7,0,0,0,0,6,10,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step41171 : Forces 14 118 11 [1,8,7,0,0,0,0,6,0,4,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step22034 : Forces 14 118 10 [1,8,7,0,0,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41166⟩, step41167⟩, step41168⟩, step41169⟩, True.intro⟩, step41170⟩, True.intro⟩, step41171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11865 : Forces 14 118 9 [1,8,7,0,0,0,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step22034
  decide +kernel

theorem step11866 : Forces 14 118 9 [1,0,7,8,0,0,0,6,0,4,0,3,2] [] Required := by
  refine priced 10002 [(323,p 0xd9ab51b2d282a9a2394818a3162882),(322,p 0xd9ab51729282a99e314818a3162882),(161,p 0xd9ab51529282689e314814a3122082),(323,p 0x6cd5a8a94941344f18a4122082),(161,p 0x6cd5a8a94941344d14a4122082),(162,p 0x6cb5a8a9494113cd14a4122082)] ?_
  decide +kernel

theorem step22035 : Forces 14 118 10 [1,0,7,0,8,0,0,6,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step79332 : Forces 14 118 12 [1,9,7,0,8,0,0,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step79333 : Forces 14 118 12 [1,9,7,11,8,0,0,6,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step127627 : Forces 14 118 13 [1,9,7,0,8,11,0,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127628 : Forces 14 118 13 [1,9,7,12,8,11,0,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step158161 : Forces 14 118 14 [1,9,7,0,8,11,12,6,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158162 : Forces 14 118 14 [1,9,7,13,8,11,12,6,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step158163 : Forces 14 118 14 [1,9,7,0,8,11,12,6,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step158164 : Forces 14 118 14 [1,9,7,0,8,11,12,6,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step127629 : Forces 14 118 13 [1,9,7,0,8,11,12,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158163⟩, True.intro⟩, step158164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127630 : Forces 14 118 13 [1,9,7,0,8,11,0,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step127631 : Forces 14 118 13 [1,9,7,0,8,11,0,6,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step79334 : Forces 14 118 12 [1,9,7,0,8,11,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127628⟩, True.intro⟩, True.intro⟩, step127629⟩, True.intro⟩, step127630⟩, True.intro⟩, step127631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79335 : Forces 14 118 12 [1,9,7,0,8,0,11,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step79336 : Forces 14 118 12 [1,9,7,0,8,0,0,6,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step79337 : Forces 14 118 12 [1,9,7,0,8,0,0,6,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step41172 : Forces 14 118 11 [1,9,7,0,8,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79333⟩, True.intro⟩, step79334⟩, step79335⟩, True.intro⟩, step79336⟩, True.intro⟩, step79337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22036 : Forces 14 118 10 [1,9,7,0,8,0,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41172
  decide +kernel

theorem step22037 : Forces 14 118 10 [1,0,7,9,8,0,0,6,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step22038 : Forces 14 118 10 [1,0,7,0,8,9,0,6,0,4,0,3,2] [] Required := by
  refine priced 10000 [(326,p 0x6cd5a8d9a941528e61272911c831a3082),(217,p 0x6cd5a8d96941524e610728d1883162882),(109,p 0x6cd5a8a94941320e610728d1483122082),(544,p 0x6cd5a8a94941120e60e728b14830e1882)] ?_
  decide +kernel

theorem step22039 : Forces 14 118 10 [1,0,7,0,8,0,9,6,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d1483122082)] ?_
  decide +kernel

theorem step22040 : Forces 14 118 10 [1,0,7,0,8,0,0,6,9,4,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x6cd5a86ad22d682a990628f1883162882),(217,p 0xd5ac89e318a10840e1882)] ?_
  decide +kernel

theorem step22041 : Forces 14 118 10 [1,0,7,0,8,0,0,6,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f1883162882),(2,p 0x1529282688e628d1083122082),(2,p 0x4c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11867 : Forces 14 118 9 [1,0,7,0,8,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step22035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step22036⟩, True.intro⟩, step22037⟩, True.intro⟩, step22038⟩, step22039⟩, True.intro⟩, step22040⟩, True.intro⟩, step22041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22042 : Forces 14 118 10 [1,0,7,0,0,8,0,6,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step79338 : Forces 14 118 12 [1,9,7,0,0,8,0,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step79339 : Forces 14 118 12 [1,9,7,11,0,8,0,6,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step127632 : Forces 14 118 13 [1,9,7,0,11,8,0,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127633 : Forces 14 118 13 [1,9,7,12,11,8,0,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step158165 : Forces 14 118 14 [1,9,7,0,11,8,12,6,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158166 : Forces 14 118 14 [1,9,7,13,11,8,12,6,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step158167 : Forces 14 118 14 [1,9,7,0,11,8,12,6,13,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step158168 : Forces 14 118 14 [1,9,7,0,11,8,12,6,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step127634 : Forces 14 118 13 [1,9,7,0,11,8,12,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158167⟩, True.intro⟩, step158168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127635 : Forces 14 118 13 [1,9,7,0,11,8,0,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step127636 : Forces 14 118 13 [1,9,7,0,11,8,0,6,0,4,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step79340 : Forces 14 118 12 [1,9,7,0,11,8,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127633⟩, True.intro⟩, True.intro⟩, step127634⟩, True.intro⟩, step127635⟩, True.intro⟩, step127636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79341 : Forces 14 118 12 [1,9,7,0,0,8,11,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step79342 : Forces 14 118 12 [1,9,7,0,0,8,0,6,11,4,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step79343 : Forces 14 118 12 [1,9,7,0,0,8,0,6,0,4,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step41173 : Forces 14 118 11 [1,9,7,0,0,8,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79339⟩, step79340⟩, True.intro⟩, step79341⟩, True.intro⟩, step79342⟩, True.intro⟩, step79343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22043 : Forces 14 118 10 [1,9,7,0,0,8,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41173
  decide +kernel

theorem step22044 : Forces 14 118 10 [1,0,7,9,0,8,0,6,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414818a31a3082),(833,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step22045 : Forces 14 118 10 [1,0,7,0,9,8,0,6,0,4,0,3,2] [] Required := by
  refine priced 10000 [(326,p 0x6cd5a8d9a941528e61272911c831a3082),(217,p 0x6cd5a8d96941524e610728d1883162882),(109,p 0x6cd5a8a94941320e610728d1483122082),(544,p 0x6cd5a8a94941120e60e728b14830e1882)] ?_
  decide +kernel

theorem step22046 : Forces 14 118 10 [1,0,7,0,0,8,9,6,0,4,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step22047 : Forces 14 118 10 [1,0,7,0,0,8,0,6,9,4,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step22048 : Forces 14 118 10 [1,0,7,0,0,8,0,6,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f1883162882),(2,p 0x1529282641cc3cd1083122082),(2,p 0x4c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11868 : Forces 14 118 9 [1,0,7,0,0,8,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step22042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step22043⟩, True.intro⟩, step22044⟩, step22045⟩, True.intro⟩, step22046⟩, True.intro⟩, step22047⟩, True.intro⟩, step22048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11869 : Forces 14 118 9 [1,0,7,0,0,0,8,6,0,4,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0xd9ab517292814939344f1883162882),(213,p 0xd9ab517292814939144d1483122082),(638,p 0xd9ab517292814939144b1483122082),(213,p 0xd9ab515292814939144b1483122082),(212,p 0xd9ab51529281293913cb1083122082),(213,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step11870 : Forces 14 118 9 [1,0,7,0,0,0,0,6,8,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0xd9ab50d5a46ad055544f1883162882),(454,p 0xd9ab50d5a45ad055344d1883162882),(455,p 0x1e318c10840e1882),(454,p 0x18c60a1082)] ?_
  decide +kernel

theorem step11871 : Forces 14 118 9 [1,0,7,0,0,0,0,6,0,4,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x365a5055344f1883162882),(2,p 0x2a52504d13cd1083122082),(2,p 0x99294113cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4986 : Forces 14 118 8 [1,0,7,0,0,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11865⟩, True.intro⟩, step11866⟩, step11867⟩, step11868⟩, step11869⟩, True.intro⟩, step11870⟩, True.intro⟩, step11871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4987 : Forces 14 118 8 [1,0,0,7,0,0,0,6,0,4,0,3,2] [] Required := by
  refine priced 10003 [(99,p 0x1b356a366a505d54c829069a3082),(99,p 0x1b356a366a505d54482906962882),(149,p 0x1b356a366a505554482906962882),(49,p 0x1b356a366a505534472906962882),(792,p 0x1b356a2a52504d13c62905922082),(50,p 0x1b356a2a52504d13c62904922082)] ?_
  decide +kernel

theorem step11872 : Forces 14 118 9 [1,0,0,0,7,0,0,6,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055320c51e6962882),(2,p 0x1b356a2a52504d11cc51a4922082),(2,p 0x356b264a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step41174 : Forces 14 118 11 [1,8,0,0,7,0,0,6,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step79344 : Forces 14 118 12 [1,8,10,0,7,0,0,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step79345 : Forces 14 118 12 [1,8,10,11,7,0,0,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step79346 : Forces 14 118 12 [1,8,10,0,7,11,0,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step127637 : Forces 14 118 13 [1,8,10,0,7,0,11,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step127638 : Forces 14 118 13 [1,8,10,12,7,0,11,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step127639 : Forces 14 118 13 [1,8,10,0,7,12,11,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step127640 : Forces 14 118 13 [1,8,10,0,7,0,11,6,12,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step127641 : Forces 14 118 13 [1,8,10,0,7,0,11,6,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step79347 : Forces 14 118 12 [1,8,10,0,7,0,11,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127638⟩, True.intro⟩, step127639⟩, True.intro⟩, True.intro⟩, step127640⟩, True.intro⟩, step127641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79348 : Forces 14 118 12 [1,8,10,0,7,0,0,6,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41554831478c41852082902),(454,p 0x366ad4356916b4154c831478c41852082902),(455,p 0x1e318c)] ?_
  decide +kernel

theorem step79349 : Forces 14 118 12 [1,8,10,0,7,0,0,6,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step41175 : Forces 14 118 11 [1,8,10,0,7,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79345⟩, True.intro⟩, step79346⟩, step79347⟩, True.intro⟩, step79348⟩, True.intro⟩, step79349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41176 : Forces 14 118 11 [1,8,0,10,7,0,0,6,0,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d969415448314398834518828c2),(527,p 0x6cd5a8d94941544831439882c518828c2),(526,p 0x1e318c)] ?_
  decide +kernel

theorem step79350 : Forces 14 118 12 [1,8,0,0,7,10,0,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step127642 : Forces 14 118 13 [1,8,11,0,7,10,0,6,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step127643 : Forces 14 118 13 [1,8,11,12,7,10,0,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step158169 : Forces 14 118 14 [1,8,11,0,7,10,12,6,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step158170 : Forces 14 118 14 [1,8,11,13,7,10,12,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step158171 : Forces 14 118 14 [1,8,11,0,7,10,12,6,13,4,0,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step158172 : Forces 14 118 14 [1,8,11,0,7,10,12,6,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step127644 : Forces 14 118 13 [1,8,11,0,7,10,12,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step158169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158171⟩, True.intro⟩, step158172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127645 : Forces 14 118 13 [1,8,11,0,7,10,0,6,12,4,0,3,2] [] Required := by
  refine priced 5001 [(373,p 0x1b356a1ab48d5a0a94730939478c41862083102),(75,p 0xd9ab50b5a488e73073942908)] ?_
  decide +kernel

theorem step127646 : Forces 14 118 13 [1,8,11,0,7,10,0,6,0,4,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step79351 : Forces 14 118 12 [1,8,11,0,7,10,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step127642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step127643⟩, True.intro⟩, True.intro⟩, step127644⟩, True.intro⟩, step127645⟩, True.intro⟩, step127646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79352 : Forces 14 118 12 [1,8,0,11,7,10,0,6,0,4,0,3,2] [] Required := by
  refine priced 10003 [(167,p 0x366ad46cd4a0a94730839441c834618830c2),(333,p 0x366ad46cd4a0a94730839441c834518828c2),(333,p 0x1b356a2a52504c839841ca2c418820c2),(334,p 0x1b356a2a525044839839ca2c418820c2)] ?_
  decide +kernel

theorem step79353 : Forces 14 118 12 [1,8,0,0,7,10,11,6,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step79354 : Forces 14 118 12 [1,8,0,0,7,10,0,6,11,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step79355 : Forces 14 118 12 [1,8,0,0,7,10,0,6,0,4,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a088e730b24318818c2)] ?_
  decide +kernel

theorem step41177 : Forces 14 118 11 [1,8,0,0,7,10,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79351⟩, step79352⟩, True.intro⟩, True.intro⟩, step79353⟩, True.intro⟩, step79354⟩, True.intro⟩, step79355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41178 : Forces 14 118 11 [1,8,0,0,7,0,10,6,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step41179 : Forces 14 118 11 [1,8,0,0,7,0,0,6,10,4,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0x6cd5a86ad235682ea94629134618830c2),(182,p 0x6cd5a86ad235682aa92629134618830c2),(545,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step41180 : Forces 14 118 11 [1,8,0,0,7,0,0,6,0,4,10,3,2] [] Required := by
  refine priced 10000 [(357,p 0x1b35282a990629134518828c2),(714,p 0x1525282288c628b24318818c2),(358,p 0x1525282278c628b24318818c2),(714,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22049 : Forces 14 118 10 [1,8,0,0,7,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41175⟩, step41176⟩, True.intro⟩, step41177⟩, step41178⟩, True.intro⟩, step41179⟩, True.intro⟩, step41180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11873 : Forces 14 118 9 [1,8,0,0,7,0,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step22049
  decide +kernel

theorem step22050 : Forces 14 118 10 [1,0,8,0,7,0,0,6,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step79356 : Forces 14 118 12 [1,9,8,0,7,0,0,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step79357 : Forces 14 118 12 [1,9,8,11,7,0,0,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step79358 : Forces 14 118 12 [1,9,8,0,7,11,0,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step79359 : Forces 14 118 12 [1,9,8,0,7,0,11,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step79360 : Forces 14 118 12 [1,9,8,0,7,0,0,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step79361 : Forces 14 118 12 [1,9,8,0,7,0,0,6,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step41181 : Forces 14 118 11 [1,9,8,0,7,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79357⟩, True.intro⟩, step79358⟩, step79359⟩, True.intro⟩, step79360⟩, True.intro⟩, step79361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22051 : Forces 14 118 10 [1,9,8,0,7,0,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41181
  decide +kernel

theorem step22052 : Forces 14 118 10 [1,0,8,9,7,0,0,6,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step22053 : Forces 14 118 10 [1,0,8,0,7,9,0,6,0,4,0,3,2] [] Required := by
  refine priced 10000 [(326,p 0x6cd5a8d9a941528e61272911c831a3082),(217,p 0x6cd5a8d96941524e610728d1883162882),(109,p 0x6cd5a8a94941320e610728d1483122082),(544,p 0x6cd5a8a94941120e60e728b14830e1882)] ?_
  decide +kernel

theorem step22054 : Forces 14 118 10 [1,0,8,0,7,0,9,6,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d1483122082)] ?_
  decide +kernel

theorem step22055 : Forces 14 118 10 [1,0,8,0,7,0,0,6,9,4,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x6cd5a86ad22d682a990628f1883162882),(217,p 0xd5ac89e318a10840e1882)] ?_
  decide +kernel

theorem step22056 : Forces 14 118 10 [1,0,8,0,7,0,0,6,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f1883162882),(2,p 0x1529282688e628d1083122082),(2,p 0x4c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11874 : Forces 14 118 9 [1,0,8,0,7,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step22050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step22051⟩, True.intro⟩, step22052⟩, True.intro⟩, step22053⟩, step22054⟩, True.intro⟩, step22055⟩, True.intro⟩, step22056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11875 : Forces 14 118 9 [1,0,0,8,7,0,0,6,0,4,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab51b2d282a99062883106962882),(2,p 0xd9ab51b2d282a99062873106962882),(1,p 0xd9ab51929282689062873106962882)] ?_
  decide +kernel

theorem step11876 : Forces 14 118 9 [1,0,0,0,7,8,0,6,0,4,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step11877 : Forces 14 118 9 [1,0,0,0,7,0,8,6,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step11878 : Forces 14 118 9 [1,0,0,0,7,0,0,6,8,4,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ab50d5a45ad055320c51e6962882),(217,p 0x6ad644f18c51238e1882)] ?_
  decide +kernel

theorem step11879 : Forces 14 118 9 [1,0,0,0,7,0,0,6,0,4,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x365a5055320c51e6962882),(2,p 0x2a52504d11cc51a4922082),(2,p 0x264a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4988 : Forces 14 118 8 [1,0,0,0,7,0,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11873⟩, step11874⟩, step11875⟩, True.intro⟩, step11876⟩, step11877⟩, True.intro⟩, step11878⟩, True.intro⟩, step11879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11880 : Forces 14 118 9 [1,0,0,0,0,7,0,6,0,4,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5054939889e6962882),(2,p 0x1b356a2a52504c839879a4922082),(2,p 0x356b264a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step41182 : Forces 14 118 11 [1,8,0,0,0,7,0,6,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step79362 : Forces 14 118 12 [1,8,10,0,0,7,0,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step79363 : Forces 14 118 12 [1,8,10,11,0,7,0,6,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step79364 : Forces 14 118 12 [1,8,10,0,11,7,0,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step79365 : Forces 14 118 12 [1,8,10,0,0,7,11,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step79366 : Forces 14 118 12 [1,8,10,0,0,7,0,6,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e62278c41852082902),(454,p 0x366ad4356916b41528e62278c41852082902)] ?_
  decide +kernel

theorem step79367 : Forces 14 118 12 [1,8,10,0,0,7,0,6,0,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step41183 : Forces 14 118 11 [1,8,10,0,0,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79363⟩, step79364⟩, True.intro⟩, step79365⟩, True.intro⟩, step79366⟩, True.intro⟩, step79367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41184 : Forces 14 118 11 [1,8,0,10,0,7,0,6,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618828c2),(416,p 0x6cd5a8a94941320e61e31482c418820c2),(417,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step41185 : Forces 14 118 11 [1,8,0,0,10,7,0,6,0,4,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x6cd5a8d9a941528e612729134618830c2),(151,p 0x6cd5a8a94941320e610728d2c418820c2),(51,p 0x6cd5a8a94941120e60e728d2c418820c2),(555,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step41186 : Forces 14 118 11 [1,8,0,0,0,7,10,6,0,4,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44d24418820c2)] ?_
  decide +kernel

theorem step41187 : Forces 14 118 11 [1,8,0,0,0,7,0,6,10,4,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x6cd5a86ad235682a51cc4cf34518828c2),(834,p 0x1218c6)] ?_
  decide +kernel

theorem step41188 : Forces 14 118 11 [1,8,0,0,0,7,0,6,0,4,10,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x1529282241cc34b24318818c2),(1428,p 0x1525282239cc34b1c318818c2),(1429,p 0x162108)] ?_
  decide +kernel

theorem step22057 : Forces 14 118 10 [1,8,0,0,0,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step41182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41183⟩, step41184⟩, step41185⟩, True.intro⟩, step41186⟩, True.intro⟩, step41187⟩, True.intro⟩, step41188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11881 : Forces 14 118 9 [1,8,0,0,0,7,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step22057
  decide +kernel

theorem step22058 : Forces 14 118 10 [1,0,8,0,0,7,0,6,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f1883162882),(2,p 0xd9ab51529282641cc3cd1083122082),(2,p 0x6ad64c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step79368 : Forces 14 118 12 [1,9,8,0,0,7,0,6,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step79369 : Forces 14 118 12 [1,9,8,11,0,7,0,6,0,4,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0x366ad46cd4a0a9473111ca40c51862883142),(555,p 0xd9ab51529282a41cc3c62902946),(278,p 0xd9ab51529282641cc3c62902946),(278,p 0xd9ab51529282641cc3462902946)] ?_
  decide +kernel

theorem step79370 : Forces 14 118 12 [1,9,8,0,11,7,0,6,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step79371 : Forces 14 118 12 [1,9,8,0,0,7,11,6,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step79372 : Forces 14 118 12 [1,9,8,0,0,7,0,6,11,4,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step79373 : Forces 14 118 12 [1,9,8,0,0,7,0,6,0,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step41189 : Forces 14 118 11 [1,9,8,0,0,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step79368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79369⟩, step79370⟩, True.intro⟩, step79371⟩, True.intro⟩, step79372⟩, True.intro⟩, step79373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22059 : Forces 14 118 10 [1,9,8,0,0,7,0,6,0,4,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41189
  decide +kernel

theorem step22060 : Forces 14 118 10 [1,0,8,9,0,7,0,6,0,4,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414818a31a3082),(833,p 0x366ad454a4a0990730f18a4122082)] ?_
  decide +kernel

theorem step22061 : Forces 14 118 10 [1,0,8,0,9,7,0,6,0,4,0,3,2] [] Required := by
  refine priced 10000 [(326,p 0x6cd5a8d9a941528e61272911c831a3082),(217,p 0x6cd5a8d96941524e610728d1883162882),(109,p 0x6cd5a8a94941320e610728d1483122082),(544,p 0x6cd5a8a94941120e60e728b14830e1882)] ?_
  decide +kernel

theorem step22062 : Forces 14 118 10 [1,0,8,0,0,7,9,6,0,4,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0x6cd5a8b94940a49c4a4c44d1883122082),(583,p 0x6cd5a8b94940a49c4a4c44d1483122082),(291,p 0x366ad454a4a04a4e44d1483122082),(194,p 0x366ad454a4a04a4e3cd1083122082),(194,p 0x1b316a2a4a503c910830e1882)] ?_
  decide +kernel

theorem step22063 : Forces 14 118 10 [1,0,8,0,0,7,0,6,9,4,0,3,2] [] Required := by
  refine priced 10000 [(213,p 0x6cd5a86ad235682a51cc4cf18831a3082),(213,p 0x6cd5a86ad235682a51cc44f18831a3082),(212,p 0x6cd5a86ad235682a51cc44f1883162882),(213,p 0x6cd5a86ad22d682a51cc44d1883122082),(213,p 0x2d6b2239cc2c910830e1882)] ?_
  decide +kernel

theorem step22064 : Forces 14 118 10 [1,0,8,0,0,7,0,6,0,4,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f1883162882),(2,p 0x1529282641cc3cd1083122082),(2,p 0x4c94a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11882 : Forces 14 118 9 [1,0,8,0,0,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step22058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step22059⟩, True.intro⟩, step22060⟩, step22061⟩, True.intro⟩, step22062⟩, True.intro⟩, step22063⟩, True.intro⟩, step22064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11883 : Forces 14 118 9 [1,0,0,8,0,7,0,6,0,4,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0xd9ab51b35282a51cc4c829069a3082),(28,p 0xd9ab51b35282a49cc4482906962882),(14,p 0xd9ab51b35282649cc3c62906922082),(111,p 0xd9ab51529282641cc3c62905922082),(681,p 0xd9ab51529282641cc3c62904922082),(14,p 0xd9ab51529282641cc3462904922082),(111,p 0xd9ab51529282241cc3462904922082)] ?_
  decide +kernel

theorem step11884 : Forces 14 118 9 [1,0,0,0,8,7,0,6,0,4,0,3,2] [] Required := by
  refine priced 10001 [(76,p 0xd9ab51b35282e51cc28e52279a3082),(86,p 0xd9ab51b35282a51cc28e52279a3082),(76,p 0xd9ab51b35282a51cc28e51e69a3082),(205,p 0xd9ab51b35282a49cc20e51e69a3082),(76,p 0xd9ab51b35282a49cc20e51e6962882),(616,p 0xd9ab51529282241cc20e51a58e1882),(681,p 0x38a1082)] ?_
  decide +kernel

theorem step11885 : Forces 14 118 9 [1,0,0,0,0,7,8,6,0,4,0,3,2] [] Required := by
  refine priced 10002 [(417,p 0xd9ab515292814938a49889e5922082),(416,p 0xd9ab515292812938949889a4922082),(417,p 0x6cd5a8a94940949c79a4922082),(417,p 0x6cd5a8a94940949c79a48e1882)] ?_
  decide +kernel

theorem step11886 : Forces 14 118 9 [1,0,0,0,0,7,0,6,8,4,0,3,2] [] Required := by
  refine priced 9998 [(94,p 0xd9ab50d5a46ad06cd398aa279a3082),(142,p 0xd9ab50d5a46ad054a39889e6962882),(519,p 0xd9ab50d5a45ad054939889e6962882),(141,p 0xd9ab50d5a45ad054939889a6922082),(1038,p 0x38a1082)] ?_
  decide +kernel

theorem step11887 : Forces 14 118 9 [1,0,0,0,0,7,0,6,0,4,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x365a5054939889e6962882),(2,p 0x2a52504c839879a4922082),(2,p 0x264a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4989 : Forces 14 118 8 [1,0,0,0,0,7,0,6,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step11880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11881⟩, step11882⟩, step11883⟩, step11884⟩, True.intro⟩, step11885⟩, True.intro⟩, step11886⟩, True.intro⟩, step11887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4990 : Forces 14 118 8 [1,0,0,0,0,0,7,6,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x1b356a2e525029272289a5922082)] ?_
  decide +kernel

theorem step4991 : Forces 14 118 8 [1,0,0,0,0,0,0,6,7,4,0,3,2] [] Required := by
  refine priced 10001 [(81,p 0x1b356a1ab48d5a0aaa89e6962882),(725,p 0x1b356a1ab48b5a0aa689e6962882),(81,p 0x1b356a1ab48b5a0aa679a5922082),(323,p 0xd5ac89e69238e1882),(242,p 0xf18c61238a1082)] ?_
  decide +kernel

theorem step4992 : Forces 14 118 8 [1,0,0,0,0,0,0,6,0,4,7,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cb4a0aa689e6962882),(2,p 0x54a4a09a279a4922082),(2,p 0x4c94a089e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2112 : Forces 14 118 7 [1,0,0,0,0,0,0,0,6,4,0,3,2] [] Required := by
  refine priced 10004 [(145,p 0x366ad4356936aaa99e6962882),(578,p 0x366ad435692eaa689e6962882),(144,p 0x366ad435692eaa689a6962882),(116,p 0x366ad435692a9a27964922082),(29,p 0x4cf1cc61238e1882),(433,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step2113 : Forces 14 118 7 [1,0,0,0,0,0,0,0,0,4,6,3,2] [] Required := by
  refine priced 58 [(4,p 0xdaeaa689e6962882),(2,p 0xaaa9a279a4922082),(2,p 0x9a689e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
