import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8962 : Forces 14 118 9 [1,0,7,0,3,0,0,5,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34177 : Forces 14 118 11 [1,8,7,0,3,0,0,5,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step34178 : Forces 14 118 11 [1,8,7,10,3,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step65266 : Forces 14 118 12 [1,8,7,0,3,10,0,5,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step65267 : Forces 14 118 12 [1,8,7,11,3,10,0,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step65268 : Forces 14 118 12 [1,8,7,0,3,10,11,5,0,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step65269 : Forces 14 118 12 [1,8,7,0,3,10,0,5,11,0,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step112204 : Forces 14 118 13 [1,8,7,0,3,10,0,5,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112205 : Forces 14 118 13 [1,8,7,12,3,10,0,5,0,11,0,4,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step112206 : Forces 14 118 13 [1,8,7,0,3,10,12,5,0,11,0,4,2] [] Required := by
  refine priced 10003 [(278,p 0x1b356a366a50292714930a49488e41862083102),(278,p 0x6cd5a8a94940949c68a41842082102),(555,p 0x1b356a2a525025271a2906),(278,p 0x1b356a2a525025271a2106)] ?_
  decide +kernel

theorem step112207 : Forces 14 118 13 [1,8,7,0,3,10,0,5,12,11,0,4,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab48d5a0b94730a39488c41862083102),(2,p 0x1b356a1ab48d5a0a92730939478c41862083102),(3,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step112208 : Forces 14 118 13 [1,8,7,0,3,10,0,5,0,11,12,4,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step65270 : Forces 14 118 12 [1,8,7,0,3,10,0,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step112204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112205⟩, True.intro⟩, True.intro⟩, step112206⟩, True.intro⟩, step112207⟩, True.intro⟩, step112208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65271 : Forces 14 118 12 [1,8,7,0,3,10,0,5,0,0,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step34179 : Forces 14 118 11 [1,8,7,0,3,10,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step65266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65267⟩, True.intro⟩, True.intro⟩, step65268⟩, True.intro⟩, step65269⟩, step65270⟩, step65271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34180 : Forces 14 118 11 [1,8,7,0,3,0,10,5,0,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step34181 : Forces 14 118 11 [1,8,7,0,3,0,0,5,10,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step65272 : Forces 14 118 12 [1,8,7,0,3,0,0,5,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step65273 : Forces 14 118 12 [1,8,7,11,3,0,0,5,0,10,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step112209 : Forces 14 118 13 [1,8,7,0,3,11,0,5,0,10,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step112210 : Forces 14 118 13 [1,8,7,12,3,11,0,5,0,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step112211 : Forces 14 118 13 [1,8,7,0,3,11,12,5,0,10,0,4,2] [] Required := by
  refine priced 9997 [(333,p 0x1b356a366a50292714930949488e41862083102),(334,p 0x6cd5a8a94940949c68a41842082102),(666,p 0x1b356a2a52502527162906)] ?_
  decide +kernel

theorem step112212 : Forces 14 118 13 [1,8,7,0,3,11,0,5,12,10,0,4,2] [] Required := by
  refine priced 40 [(1,p 0x1b356a1ab48d5a0b94730a39488c41862083102),(2,p 0x1b356a1ab48d5a0a92730939478c41862083102),(3,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step112213 : Forces 14 118 13 [1,8,7,0,3,11,0,5,0,10,12,4,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step65274 : Forces 14 118 12 [1,8,7,0,3,11,0,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step112209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112210⟩, True.intro⟩, True.intro⟩, step112211⟩, True.intro⟩, step112212⟩, True.intro⟩, step112213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65275 : Forces 14 118 12 [1,8,7,0,3,0,11,5,0,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step65276 : Forces 14 118 12 [1,8,7,0,3,0,0,5,11,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step65277 : Forces 14 118 12 [1,8,7,0,3,0,0,5,0,10,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step34182 : Forces 14 118 11 [1,8,7,0,3,0,0,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step65272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65273⟩, True.intro⟩, step65274⟩, step65275⟩, True.intro⟩, step65276⟩, True.intro⟩, step65277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34183 : Forces 14 118 11 [1,8,7,0,3,0,0,5,0,0,10,4,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step18150 : Forces 14 118 10 [1,8,7,0,3,0,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34178⟩, True.intro⟩, step34179⟩, step34180⟩, True.intro⟩, step34181⟩, step34182⟩, step34183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8963 : Forces 14 118 9 [1,8,7,0,3,0,0,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18150
  decide +kernel

theorem step8964 : Forces 14 118 9 [1,0,7,8,3,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step8965 : Forces 14 118 9 [1,0,7,0,3,8,0,5,0,0,0,4,2] [] Required := by
  refine priced 10004 [(185,p 0xdb6d9a941528e61272911c831a3082),(371,p 0xdb6d9a941524e612729118831a3082),(370,p 0xdb6a94941120e610728d14830e1882),(185,p 0x1b55325282239cc10840e1882),(185,p 0xdaa4a521ce70e1882)] ?_
  decide +kernel

theorem step18151 : Forces 14 118 10 [1,0,7,0,3,0,8,5,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step65278 : Forces 14 118 12 [1,9,7,0,3,0,8,5,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step65279 : Forces 14 118 12 [1,9,7,11,3,0,8,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step65280 : Forces 14 118 12 [1,9,7,0,3,11,8,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(75,p 0x36db66a50292714930a49488e41862083102),(301,p 0x36dae5250292712930949478c41852082902),(902,p 0x36daa525025271a2906),(527,p 0x6d55494a02908)] ?_
  decide +kernel

theorem step65281 : Forces 14 118 12 [1,9,7,0,3,0,8,5,11,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step65282 : Forces 14 118 12 [1,9,7,0,3,0,8,5,0,11,0,4,2] [] Required := by
  refine priced 10002 [(571,p 0x366ad464a4a0524e4c831468a41852082902),(286,p 0x366ad45ca4a0524e44831468a41852082902),(572,p 0xd9ab515292812939120c5162906)] ?_
  decide +kernel

theorem step65283 : Forces 14 118 12 [1,9,7,0,3,0,8,5,0,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34184 : Forces 14 118 11 [1,9,7,0,3,0,8,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step65278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65279⟩, True.intro⟩, step65280⟩, True.intro⟩, True.intro⟩, step65281⟩, step65282⟩, step65283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18152 : Forces 14 118 10 [1,9,7,0,3,0,8,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step34184
  decide +kernel

theorem step18153 : Forces 14 118 10 [1,0,7,9,3,0,8,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398818c3162882),(2,p 0x36daa5250252722398a18c4122082),(2,p 0xdaa992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18154 : Forces 14 118 10 [1,0,7,0,3,9,8,5,0,0,0,4,2] [] Required := by
  refine priced 9998 [(182,p 0x6db6cd4a0524e292614929118831a3082),(30,p 0x6db6cd4a0524e292612929118831a3082),(91,p 0x6db6cd4a04a4e252612929118831a3082),(30,p 0x36db66a50252712930d18831a3082),(182,p 0x36dae5a50252712930d1883122082),(606,p 0x1b6d5292812938d1083122082),(303,p 0x36aa64a5010840e1882),(364,p 0xa1082)] ?_
  decide +kernel

theorem step18155 : Forces 14 118 10 [1,0,7,0,3,0,8,5,9,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628d1883162882),(1,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step18156 : Forces 14 118 10 [1,0,7,0,3,0,8,5,0,9,0,4,2] [] Required := by
  refine priced 10000 [(615,p 0x6cd5a8d96940a49c990628f1883162882),(154,p 0x6cd5a8b94940949c890628d1483162882),(462,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step18157 : Forces 14 118 10 [1,0,7,0,3,0,8,5,0,0,9,4,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step8966 : Forces 14 118 9 [1,0,7,0,3,0,8,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step18151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18152⟩, True.intro⟩, step18153⟩, True.intro⟩, step18154⟩, True.intro⟩, True.intro⟩, step18155⟩, step18156⟩, step18157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8967 : Forces 14 118 9 [1,0,7,0,3,0,0,5,8,0,0,4,2] [] Required := by
  refine priced 10001 [(182,p 0xdb66a9235482a992628f1883162882),(273,p 0xdb66a922d482a992628f1883162882),(181,p 0xdb66a922d482a990628d1883162882),(273,p 0xdb65a9229482a990628d1883162882),(455,p 0x6ca52889a318a10840e1882)] ?_
  decide +kernel

theorem step18158 : Forces 14 118 10 [1,0,7,0,3,0,0,5,0,8,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f1883162882),(2,p 0xd9ab51529282688e628d1083122082),(2,p 0x6ad64c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step65284 : Forces 14 118 12 [1,9,7,0,3,0,0,5,0,8,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step65285 : Forces 14 118 12 [1,9,7,11,3,0,0,5,0,8,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step65286 : Forces 14 118 12 [1,9,7,0,3,11,0,5,0,8,0,4,2] [] Required := by
  refine priced 10002 [(128,p 0x366ad46cd4a0a94730939488e41862083102),(385,p 0x366ad46cd4a0a92730939478c41862083102),(128,p 0xd9ab51529282641cc20e51a2906),(385,p 0xd9ab51529282241cc20e51a2906),(128,p 0xd9ab51529282241cc20e5162906)] ?_
  decide +kernel

theorem step65287 : Forces 14 118 12 [1,9,7,0,3,0,11,5,0,8,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step65288 : Forces 14 118 12 [1,9,7,0,3,0,0,5,11,8,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step65289 : Forces 14 118 12 [1,9,7,0,3,0,0,5,0,8,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step34185 : Forces 14 118 11 [1,9,7,0,3,0,0,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step65284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65285⟩, True.intro⟩, step65286⟩, step65287⟩, True.intro⟩, step65288⟩, True.intro⟩, step65289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18159 : Forces 14 118 10 [1,9,7,0,3,0,0,5,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step34185
  decide +kernel

theorem step18160 : Forces 14 118 10 [1,0,7,9,3,0,0,5,0,8,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398818c3162882),(2,p 0x366ad454a4a09a2398a18c4122082),(2,p 0x356b264a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18161 : Forces 14 118 10 [1,0,7,0,3,9,0,5,0,8,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a8d9a941528e612728f1c831a3082),(1,p 0x6cd5a8b94941320e610728d1883122082),(1,p 0x6cd5a8a94941120e60e728b10830e1882)] ?_
  decide +kernel

theorem step18162 : Forces 14 118 10 [1,0,7,0,3,0,9,5,0,8,0,4,2] [] Required := by
  refine priced 10000 [(615,p 0x6cd5a8d96940a49c990628f1883162882),(154,p 0x6cd5a8b94940949c890628d1483162882),(462,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step18163 : Forces 14 118 10 [1,0,7,0,3,0,0,5,9,8,0,4,2] [] Required := by
  refine priced 5002 [(435,p 0x6cd5a86ad22d682a990628f1883162882),(217,p 0xd5ac89e318a10840e1882)] ?_
  decide +kernel

theorem step18164 : Forces 14 118 10 [1,0,7,0,3,0,0,5,0,8,9,4,2] [] Required := by
  refine priced 10000 [(135,p 0x1b31282a992628f18831a2882),(541,p 0x1b2d282a990628f1883162882),(157,p 0x17292826890628d1483162882),(45,p 0x15292826890628b14830e1882),(90,p 0x15252826890628b14830e1882),(91,p 0x5494a089e398a14840e1882),(45,p 0x4c94a089e318a14840e1882),(157,p 0x4c94a089e318a10840e1882),(45,p 0x4c94a089a318a10840e1882),(1307,p 0x1084)] ?_
  decide +kernel

theorem step8968 : Forces 14 118 9 [1,0,7,0,3,0,0,5,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step18158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18159⟩, True.intro⟩, step18160⟩, True.intro⟩, step18161⟩, step18162⟩, True.intro⟩, step18163⟩, True.intro⟩, step18164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8969 : Forces 14 118 9 [1,0,7,0,3,0,0,5,0,0,8,4,2] [] Required := by
  refine priced 9998 [(143,p 0x6db35282a99262911c831a3082),(71,p 0x6db35282a990628f1883162882),(357,p 0x6db2d282a990628f1883162882),(286,p 0x6d525282688e628b14830e1882),(143,p 0x174c94a089e318a14840e1882),(714,p 0x174c94a089a318a14840e1882),(143,p 0x154c94a089a318a14840e1882)] ?_
  decide +kernel

theorem step3735 : Forces 14 118 8 [1,0,7,0,3,0,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step8962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8963⟩, True.intro⟩, step8964⟩, True.intro⟩, step8965⟩, step8966⟩, True.intro⟩, step8967⟩, step8968⟩, step8969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3736 : Forces 14 118 8 [1,0,0,7,3,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(120,p 0x1b6db2d282a99062883106962882),(723,p 0x1b6db2d282a99062873106962882),(121,p 0x1b6d525282689062873106962882),(120,p 0xdaa99294113c631438e1882)] ?_
  decide +kernel

theorem step3737 : Forces 14 118 8 [1,0,0,0,3,7,0,5,0,0,0,4,2] [] Required := by
  refine priced 10003 [(15,p 0x1b6db35283659cc28e5268a24082),(101,p 0x1b6db35282a49cc24e52279a3082),(339,p 0x1b6db35282a49cc24e51e69a3082),(101,p 0x1b6db2d282a49cc24e51e69a3082),(432,p 0x1b6d529282241cc20e51a58e1882),(293,p 0xdaa99294111ce61238e1882)] ?_
  decide +kernel

theorem step8970 : Forces 14 118 9 [1,0,0,0,3,0,7,5,0,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939320c51e6962882),(2,p 0x1b6d529281293911cc51a4922082),(2,p 0xdaa992940f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34186 : Forces 14 118 11 [1,8,0,0,3,0,7,5,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step65290 : Forces 14 118 12 [1,8,10,0,3,0,7,5,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step65291 : Forces 14 118 12 [1,8,10,11,3,0,7,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step65292 : Forces 14 118 12 [1,8,10,0,3,11,7,5,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step65293 : Forces 14 118 12 [1,8,10,0,3,0,7,5,11,0,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x36d9aa48b520528e4c931478c41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step65294 : Forces 14 118 12 [1,8,10,0,3,0,7,5,0,11,0,4,2] [] Required := by
  refine priced 10002 [(571,p 0x366ad464a4a0524e4c831468a41852082902),(286,p 0x366ad45ca4a0524e44831468a41852082902),(572,p 0xd9ab515292812939120c5162906)] ?_
  decide +kernel

theorem step150014 : Forces 14 118 14 [1,8,10,0,3,0,7,5,0,0,11,4,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c831478c41852082902),(2,p 0x1b54a4a04a4e44731468841842082102),(2,p 0xaa64a503c63142108)] ?_
  decide +kernel

theorem step150015 : Forces 14 118 14 [1,8,10,13,3,0,7,5,0,0,11,4,2] [] Required := by
  refine priced 58 [(4,p 0x36d96940a49c99062873103186),(2,p 0x1b54a4a04a4e4473143188),(2,p 0x55325281e318a)] ?_
  decide +kernel

theorem step150016 : Forces 14 118 14 [1,8,10,0,3,13,7,5,0,0,11,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x36a94940949c68841842082102),(1428,p 0x154c94a02108)] ?_
  decide +kernel

theorem step150017 : Forces 14 118 14 [1,8,10,0,3,0,7,5,13,0,11,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step150018 : Forces 14 118 14 [1,8,10,0,3,0,7,5,0,13,11,4,2] [] Required := by
  refine priced 10002 [(196,p 0x6cd4a05a4e4c931488c41852082902),(588,p 0x5ca4a0524e44831468a41852082902),(589,p 0x15292812939120c5162906)] ?_
  decide +kernel

theorem step112214 : Forces 14 118 13 [1,8,10,0,3,0,7,5,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step150014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150015⟩, True.intro⟩, step150016⟩, True.intro⟩, True.intro⟩, step150017⟩, step150018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65295 : Forces 14 118 12 [1,8,10,0,3,0,7,5,0,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step112214
  decide +kernel

theorem step34187 : Forces 14 118 11 [1,8,10,0,3,0,7,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step65290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65291⟩, True.intro⟩, step65292⟩, True.intro⟩, True.intro⟩, step65293⟩, step65294⟩, step65295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34188 : Forces 14 118 11 [1,8,0,10,3,0,7,5,0,0,0,4,2] [] Required := by
  refine priced 10003 [(256,p 0x6db6cb4a0524e4c9314418834518828c2),(513,p 0x6db6cb4a0524e4c8314398834518828c2),(257,p 0x6db54a4a04a4e44831431882c518828c2)] ?_
  decide +kernel

theorem step34189 : Forces 14 118 11 [1,8,0,0,3,10,7,5,0,0,0,4,2] [] Required := by
  refine priced 10006 [(556,p 0x6db6cb4a0524e252612929134618830c2),(1111,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step34190 : Forces 14 118 11 [1,8,0,0,3,0,7,5,10,0,0,4,2] [] Required := by
  refine priced 49 [(1,p 0x6db354918a40a51c992629134518828c2),(2,p 0x6db354918a40a51c992628f34518828c2),(1,p 0x6db354916a40a51c992628f34518828c2),(2,p 0x6ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step34191 : Forces 14 118 11 [1,8,0,0,3,0,7,5,0,10,0,4,2] [] Required := by
  refine priced 10003 [(20,p 0x6cd5a8d9a940d49ca9462913c618830c2),(201,p 0x6cd5a8d9a940b49c992629134518828c2),(41,p 0x6cd5a8b94940a49c990629134518828c2),(523,p 0x6cd5a8b94940a49c890628d2c518828c2),(523,p 0x6cd5a8a94940949c890628b2c318818c2)] ?_
  decide +kernel

theorem step65296 : Forces 14 118 12 [1,8,0,0,3,0,7,5,0,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150019 : Forces 14 118 14 [1,8,11,0,3,0,7,5,0,0,10,4,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c831478c41852082902),(2,p 0x1b54a4a04a4e44731468841842082102),(2,p 0xaa64a503c63142108)] ?_
  decide +kernel

theorem step150020 : Forces 14 118 14 [1,8,11,13,3,0,7,5,0,0,10,4,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step150021 : Forces 14 118 14 [1,8,11,0,3,13,7,5,0,0,10,4,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step150022 : Forces 14 118 14 [1,8,11,0,3,0,7,5,13,0,10,4,2] [] Required := by
  refine priced 2 [(1,p 0x52943463142908),(1,p 0x5294)] ?_
  decide +kernel

theorem step150023 : Forces 14 118 14 [1,8,11,0,3,0,7,5,0,13,10,4,2] [] Required := by
  refine priced 10002 [(196,p 0x6cd4a05a4e4c931488c41852082902),(588,p 0x5ca4a0524e44831468a41852082902),(589,p 0x15292812939120c5162906)] ?_
  decide +kernel

theorem step112215 : Forces 14 118 13 [1,8,11,0,3,0,7,5,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step150019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150020⟩, True.intro⟩, step150021⟩, True.intro⟩, True.intro⟩, step150022⟩, step150023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65297 : Forces 14 118 12 [1,8,11,0,3,0,7,5,0,0,10,4,2] [] Required := by
  refine advance 6 8 ?_ step112215
  decide +kernel

theorem step65298 : Forces 14 118 12 [1,8,0,11,3,0,7,5,0,0,10,4,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step65299 : Forces 14 118 12 [1,8,0,0,3,11,7,5,0,0,10,4,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step65300 : Forces 14 118 12 [1,8,0,0,3,0,7,5,11,0,10,4,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step65301 : Forces 14 118 12 [1,8,0,0,3,0,7,5,0,11,10,4,2] [] Required := by
  refine priced 10003 [(536,p 0xd96940a49c890628f2c518828c2),(178,p 0xb94940a49c890628d2c518828c2),(179,p 0xa94940949c890628d2c318818c2),(357,p 0xa94940949c890628b2c318818c2),(179,p 0xa92940949c890628b2c318818c2)] ?_
  decide +kernel

theorem step34192 : Forces 14 118 11 [1,8,0,0,3,0,7,5,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step65296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65297⟩, step65298⟩, True.intro⟩, step65299⟩, True.intro⟩, True.intro⟩, step65300⟩, step65301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18165 : Forces 14 118 10 [1,8,0,0,3,0,7,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34187⟩, step34188⟩, True.intro⟩, step34189⟩, True.intro⟩, True.intro⟩, step34190⟩, step34191⟩, step34192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8971 : Forces 14 118 9 [1,8,0,0,3,0,7,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18165
  decide +kernel

theorem step18166 : Forces 14 118 10 [1,0,8,0,3,0,7,5,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step65302 : Forces 14 118 12 [1,9,8,0,3,0,7,5,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step65303 : Forces 14 118 12 [1,9,8,11,3,0,7,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step65304 : Forces 14 118 12 [1,9,8,0,3,11,7,5,0,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step65305 : Forces 14 118 12 [1,9,8,0,3,0,7,5,11,0,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x36d9aa48b520528e4c931478c41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step65306 : Forces 14 118 12 [1,9,8,0,3,0,7,5,0,11,0,4,2] [] Required := by
  refine priced 10002 [(571,p 0x366ad464a4a0524e4c831468a41852082902),(286,p 0x366ad45ca4a0524e44831468a41852082902),(572,p 0xd9ab515292812939120c5162906)] ?_
  decide +kernel

theorem step65307 : Forces 14 118 12 [1,9,8,0,3,0,7,5,0,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step34193 : Forces 14 118 11 [1,9,8,0,3,0,7,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step65302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65303⟩, True.intro⟩, step65304⟩, True.intro⟩, True.intro⟩, step65305⟩, step65306⟩, step65307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18167 : Forces 14 118 10 [1,9,8,0,3,0,7,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step34193
  decide +kernel

theorem step18168 : Forces 14 118 10 [1,0,8,9,3,0,7,5,0,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step18169 : Forces 14 118 10 [1,0,8,0,3,9,7,5,0,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step18170 : Forces 14 118 10 [1,0,8,0,3,0,7,5,9,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6db354916a40a51c992628d1883162882),(1,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step18171 : Forces 14 118 10 [1,0,8,0,3,0,7,5,0,9,0,4,2] [] Required := by
  refine priced 10000 [(615,p 0x6cd5a8d96940a49c990628f1883162882),(154,p 0x6cd5a8b94940949c890628d1483162882),(462,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step18172 : Forces 14 118 10 [1,0,8,0,3,0,7,5,0,0,9,4,2] [] Required := by
  refine priced 10003 [(268,p 0x36d9a940c49c992628f1883162882),(446,p 0x36a94940949c890628d1483162882),(447,p 0x36a94940949c890628b14830e1882),(625,p 0x55325281a318a14840e1882)] ?_
  decide +kernel

theorem step8972 : Forces 14 118 9 [1,0,8,0,3,0,7,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step18166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18167⟩, True.intro⟩, step18168⟩, True.intro⟩, step18169⟩, True.intro⟩, True.intro⟩, step18170⟩, step18171⟩, step18172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8973 : Forces 14 118 9 [1,0,0,8,3,0,7,5,0,0,0,4,2] [] Required := by
  refine priced 10000 [(843,p 0xdb6d96940a49c99062873106962882),(121,p 0xdb6a92940949c89062873106962882),(120,p 0x36aa64a503c631438e1882)] ?_
  decide +kernel

theorem step8974 : Forces 14 118 9 [1,0,0,0,3,8,7,5,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e25261e6962882),(2,p 0x36daa525025271a4922082),(2,p 0x1b55325281238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step8975 : Forces 14 118 9 [1,0,0,0,3,0,7,5,8,0,0,4,2] [] Required := by
  refine priced 5002 [(345,p 0xdb66a92354816a39324c5227962882),(172,p 0xd94a50f18c51648e1882)] ?_
  decide +kernel

theorem step8976 : Forces 14 118 9 [1,0,0,0,3,0,7,5,0,8,0,4,2] [] Required := by
  refine priced 10000 [(513,p 0xd9ab51b2d2814939320c51e6962882),(256,p 0xd9ab517292814939120c51a5962882),(513,p 0xd9ab515292812939120c51658e1882)] ?_
  decide +kernel

theorem step8977 : Forces 14 118 9 [1,0,0,0,3,0,7,5,0,0,8,4,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step3738 : Forces 14 118 8 [1,0,0,0,3,0,7,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step8970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8971⟩, step8972⟩, step8973⟩, True.intro⟩, step8974⟩, True.intro⟩, True.intro⟩, step8975⟩, step8976⟩, step8977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3739 : Forces 14 118 8 [1,0,0,0,3,0,0,5,7,0,0,4,2] [] Required := by
  refine priced 10001 [(141,p 0x1b6cd5246a9055324c51e6962882),(563,p 0x1b6cd5245a9055324c51e6962882),(141,p 0x1b6cd5245a9055324c51a6962882),(423,p 0x36529444d18c51638e1882)] ?_
  decide +kernel

theorem step8978 : Forces 14 118 9 [1,0,0,0,3,0,0,5,0,7,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055320c51e6962882),(2,p 0x1b356a2a52504d11cc51a4922082),(2,p 0x356b264a5044f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step34194 : Forces 14 118 11 [1,8,0,0,3,0,0,5,0,7,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step65308 : Forces 14 118 12 [1,8,10,0,3,0,0,5,0,7,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step65309 : Forces 14 118 12 [1,8,10,11,3,0,0,5,0,7,0,4,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step65310 : Forces 14 118 12 [1,8,10,0,3,11,0,5,0,7,0,4,2] [] Required := by
  refine priced 10002 [(128,p 0x366ad46cd4a0a94730939488e41862083102),(385,p 0x366ad46cd4a0a92730939478c41862083102),(128,p 0xd9ab51529282641cc20e51a2906),(385,p 0xd9ab51529282241cc20e51a2906),(128,p 0xd9ab51529282241cc20e5162906)] ?_
  decide +kernel

theorem step65311 : Forces 14 118 12 [1,8,10,0,3,0,11,5,0,7,0,4,2] [] Required := by
  refine priced 10000 [(263,p 0x366ad46cd4a0524e4c931488c41852082902),(526,p 0x366ad45ca4a0524e44831468a41852082902),(527,p 0xd9ab515292812939120c5162906)] ?_
  decide +kernel

theorem step65312 : Forces 14 118 12 [1,8,10,0,3,0,0,5,11,7,0,4,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step65313 : Forces 14 118 12 [1,8,10,0,3,0,0,5,0,7,11,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step34195 : Forces 14 118 11 [1,8,10,0,3,0,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step65308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step65309⟩, True.intro⟩, step65310⟩, step65311⟩, True.intro⟩, step65312⟩, True.intro⟩, step65313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34196 : Forces 14 118 11 [1,8,0,10,3,0,0,5,0,7,0,4,2] [] Required := by
  refine priced 82 [(1,p 0x6cd5a8d9694154c8314418834618830c2),(6,p 0x6cd5a8d9694154c8314398834518828c2),(1,p 0x6cd5a8a949413448314398834518828c2)] ?_
  decide +kernel

theorem step34197 : Forces 14 118 11 [1,8,0,0,3,10,0,5,0,7,0,4,2] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a8d9a941524e612729134618830c2),(527,p 0x6cd5a8a94941320e610728d2c318818c2),(526,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step34198 : Forces 14 118 11 [1,8,0,0,3,0,10,5,0,7,0,4,2] [] Required := by
  refine priced 10003 [(20,p 0x6cd5a8d9a940d49ca9462913c618830c2),(201,p 0x6cd5a8d9a940b49c992629134518828c2),(41,p 0x6cd5a8b94940a49c990629134518828c2),(523,p 0x6cd5a8b94940a49c890628d2c518828c2),(523,p 0x6cd5a8a94940949c890628b2c318818c2)] ?_
  decide +kernel

theorem step34199 : Forces 14 118 11 [1,8,0,0,3,0,0,5,10,7,0,4,2] [] Required := by
  refine priced 10001 [(395,p 0x6cd5a86ad235682aa92628f34618830c2),(526,p 0x6cd5a86ad22d682a990628d2c518828c2),(132,p 0x78c63091c318818c2),(131,p 0x3c631818c6)] ?_
  decide +kernel

theorem step34200 : Forces 14 118 11 [1,8,0,0,3,0,0,5,0,7,10,4,2] [] Required := by
  refine priced 9998 [(496,p 0x1b31282a890629134518828c2),(142,p 0x17292826890628f2c518828c2),(71,p 0x15292822890628d2c318818c2),(1135,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step18173 : Forces 14 118 10 [1,8,0,0,3,0,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step34194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34195⟩, step34196⟩, True.intro⟩, step34197⟩, step34198⟩, True.intro⟩, step34199⟩, True.intro⟩, step34200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8979 : Forces 14 118 9 [1,8,0,0,3,0,0,5,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18173
  decide +kernel

theorem step8980 : Forces 14 118 9 [1,0,8,0,3,0,0,5,0,7,0,4,2] [] Required := by
  refine priced 10000 [(149,p 0xd9ab51b35282aa92629118831a3082),(150,p 0xd9ab51b2d282a990628f1883162882),(298,p 0xd9ab51b2d282a890628d1883162882),(149,p 0xd9ab517292826890628d1883162882),(448,p 0xd9ab515292826890628b14830e1882)] ?_
  decide +kernel

theorem step8981 : Forces 14 118 9 [1,0,0,8,3,0,0,5,0,7,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a99062873106962882),(1,p 0xd9ab51529282688e62863104922082)] ?_
  decide +kernel

theorem step8982 : Forces 14 118 9 [1,0,0,0,3,8,0,5,0,7,0,4,2] [] Required := by
  refine priced 9998 [(617,p 0xd9ab51b35282a49cc24e52269a3082),(62,p 0xd9ab51529282241cc20e51a6962882),(370,p 0xd9ab51525282241cc20e51638e1882)] ?_
  decide +kernel

theorem step8983 : Forces 14 118 9 [1,0,0,0,3,0,8,5,0,7,0,4,2] [] Required := by
  refine priced 10000 [(513,p 0xd9ab51b2d2814939320c51e6962882),(256,p 0xd9ab517292814939120c51a5962882),(513,p 0xd9ab515292812939120c51658e1882)] ?_
  decide +kernel

theorem step8984 : Forces 14 118 9 [1,0,0,0,3,0,0,5,8,7,0,4,2] [] Required := by
  refine priced 10000 [(135,p 0xd9ab50d5a462d055324c51e69a2882),(541,p 0xd9ab50d5a45ad055320c51e6962882),(157,p 0x6cd5a85ad24d120c51a5962882),(135,p 0x366ad44d120c51658e1882),(91,p 0x3662d444f1cc51638e1882),(45,p 0x6ad644f18c51638e1882),(157,p 0x6ad644f18c51238e1882),(45,p 0x6ad644d18c51238e1882),(1307,p 0x1084)] ?_
  decide +kernel

theorem step8985 : Forces 14 118 9 [1,0,0,0,3,0,0,5,0,7,8,4,2] [] Required := by
  refine priced 10000 [(135,p 0x36625055324c51e69a2882),(541,p 0x365a5055320c51e6962882),(157,p 0x2e52504d120c51a5962882),(45,p 0x2a52504d120c51658e1882),(90,p 0x2a4a504d120c51658e1882),(91,p 0x2a4a5044f1cc51638e1882),(45,p 0x264a5044f18c51638e1882),(157,p 0x264a5044f18c51238e1882),(45,p 0x264a5044d18c51238e1882),(1307,p 0x1084)] ?_
  decide +kernel

theorem step3740 : Forces 14 118 8 [1,0,0,0,3,0,0,5,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step8978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8979⟩, step8980⟩, step8981⟩, True.intro⟩, step8982⟩, step8983⟩, True.intro⟩, step8984⟩, True.intro⟩, step8985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3741 : Forces 14 118 8 [1,0,0,0,3,0,0,5,0,0,7,4,2] [] Required := by
  refine priced 10001 [(440,p 0xdb66a5055324c5226962882),(150,p 0xdae52504d120c51a5962882),(101,p 0xdaa4a504d120c51a58e1882),(100,p 0xdaa4a504511cc51658e1882),(993,p 0xba64a5044d18c51638e1882),(12,p 0xaa64a5044d18c51638e1882),(227,p 0x2a4a5244d18c51638a1082)] ?_
  decide +kernel

theorem step814 : Forces 14 118 6 [1,0,0,0,3,0,0,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(811,p 0x36d9aa49755324c51e6962882),(90,p 0x36d9aa4954d11cc51a5962882),(270,p 0xd94a5133cd18c51238e1882),(270,p 0x16b58739c38a1082),(586,p 0xa1082)] ?_
  decide +kernel

theorem step3742 : Forces 14 118 8 [1,0,0,0,3,0,0,0,0,5,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d755320c51e6962882),(2,p 0x366ad45554d11cc51a4922082),(2,p 0x6ad64d344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18174 : Forces 14 118 10 [1,7,0,0,3,0,0,0,0,5,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

end Pure14L118
