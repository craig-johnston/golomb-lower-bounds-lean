import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6427 : Forces 14 118 9 [1,0,7,0,6,0,0,4,0,0,0,2,3] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f1883162882),(2,p 0x1b6d529282688e628d1083122082),(2,p 0x6d54c94a089e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step26065 : Forces 14 118 11 [1,8,7,0,6,0,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step26066 : Forces 14 118 11 [1,8,7,10,6,0,0,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step26067 : Forces 14 118 11 [1,8,7,0,6,10,0,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step48212 : Forces 14 118 12 [1,8,7,0,6,0,10,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step48213 : Forces 14 118 12 [1,8,7,11,6,0,10,4,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step48214 : Forces 14 118 12 [1,8,7,0,6,11,10,4,0,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b6d5292814938949868a41842082102),(1,p 0xdb6a94940949c68a41842082102),(2,p 0x6554c94a02108)] ?_
  decide +kernel

theorem step48215 : Forces 14 118 12 [1,8,7,0,6,0,10,4,11,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step48216 : Forces 14 118 12 [1,8,7,0,6,0,10,4,0,11,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step48217 : Forces 14 118 12 [1,8,7,0,6,0,10,4,0,0,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26068 : Forces 14 118 11 [1,8,7,0,6,0,10,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step48212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48213⟩, True.intro⟩, step48214⟩, True.intro⟩, True.intro⟩, step48215⟩, step48216⟩, step48217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26069 : Forces 14 118 11 [1,8,7,0,6,0,0,4,10,0,0,2,3] [] Required := by
  refine priced 10000 [(95,p 0x6db35491aa4154c931488c41862083102),(667,p 0x6db354918a4154c931478c41852082902),(190,p 0xdaa52924cf18c5162106),(191,p 0x36529444d18c5162106),(190,p 0xc94a5113463142108)] ?_
  decide +kernel

theorem step48218 : Forces 14 118 12 [1,8,7,0,6,0,0,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step48219 : Forces 14 118 12 [1,8,7,11,6,0,0,4,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step86442 : Forces 14 118 13 [1,8,7,0,6,11,0,4,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86443 : Forces 14 118 13 [1,8,7,12,6,11,0,4,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step86444 : Forces 14 118 13 [1,8,7,0,6,11,12,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step86445 : Forces 14 118 13 [1,8,7,0,6,11,0,4,12,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step86446 : Forces 14 118 13 [1,8,7,0,6,11,0,4,0,10,12,2,3] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step48220 : Forces 14 118 12 [1,8,7,0,6,11,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step86442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86443⟩, True.intro⟩, True.intro⟩, step86444⟩, True.intro⟩, step86445⟩, True.intro⟩, step86446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48221 : Forces 14 118 12 [1,8,7,0,6,0,11,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step48222 : Forces 14 118 12 [1,8,7,0,6,0,0,4,11,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step48223 : Forces 14 118 12 [1,8,7,0,6,0,0,4,0,10,11,2,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step26070 : Forces 14 118 11 [1,8,7,0,6,0,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step48218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48219⟩, True.intro⟩, step48220⟩, step48221⟩, True.intro⟩, step48222⟩, True.intro⟩, step48223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26071 : Forces 14 118 11 [1,8,7,0,6,0,0,4,0,0,10,2,3] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step13564 : Forces 14 118 10 [1,8,7,0,6,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step26065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26066⟩, True.intro⟩, step26067⟩, step26068⟩, True.intro⟩, step26069⟩, step26070⟩, step26071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6428 : Forces 14 118 9 [1,8,7,0,6,0,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step13564
  decide +kernel

theorem step6429 : Forces 14 118 9 [1,0,7,8,6,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398818c3162882),(2,p 0x6db54a4a09a2398a18c4122082),(2,p 0x36aa64a5044f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step6430 : Forces 14 118 9 [1,0,7,0,6,8,0,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(23,p 0xdb6d9a941528e61272911c831a3082),(452,p 0xdb6d9a941524e612728f18831a3082),(458,p 0xdb6a94941320e610728d1483122082),(53,p 0xdb6a94941120e60e728b10830e1882),(411,p 0x1b55325282239cc10840e1882),(322,p 0x294a0a1082)] ?_
  decide +kernel

theorem step6431 : Forces 14 118 9 [1,0,7,0,6,0,8,4,0,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0xdb6d94940a49c990628d1483162882),(833,p 0xdb6a94940949c890628b1483122082),(208,p 0xdaaa92940949c88e628b10830e1882),(209,p 0xdaaa92940949c78c628b10830e1882)] ?_
  decide +kernel

theorem step6432 : Forces 14 118 9 [1,0,7,0,6,0,0,4,8,0,0,2,3] [] Required := by
  refine priced 10002 [(152,p 0xdb66a9235482a992628d1883162882),(757,p 0xdb66a9229482a992628d1883162882),(227,p 0x1b294a2268c628b10830e1882),(228,p 0x6ca52889a318a10840e1882)] ?_
  decide +kernel

theorem step6433 : Forces 14 118 9 [1,0,7,0,6,0,0,4,0,8,0,2,3] [] Required := by
  refine priced 10001 [(625,p 0xd9ab51b2d282a990628d1883162882),(417,p 0xd9ab515292826890628d1483122082),(208,p 0xd9ab515292826890628b14830e1882),(208,p 0x18c60a1082)] ?_
  decide +kernel

theorem step6434 : Forces 14 118 9 [1,0,7,0,6,0,0,4,0,0,8,2,3] [] Required := by
  refine priced 10002 [(480,p 0x6db31282a990628d1883162882),(121,p 0x6db312826890628d1883162882),(435,p 0x6d5252826890628d1483122082),(30,p 0x6d325282278c628b10830e1882),(120,p 0x55325282278c628b10830e1882),(346,p 0x154c94a089e318a10840e1882),(30,p 0x154c94a089a318a10840e1882),(120,p 0x553252822318c10840e1882)] ?_
  decide +kernel

theorem step2832 : Forces 14 118 8 [1,0,7,0,6,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step6427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6428⟩, True.intro⟩, step6429⟩, True.intro⟩, step6430⟩, step6431⟩, True.intro⟩, step6432⟩, step6433⟩, step6434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2833 : Forces 14 118 8 [1,0,0,7,6,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 10003 [(44,p 0x1b6db35282a992628831079a3082),(233,p 0x1b6db2d282a99062883106962882),(407,p 0x1b6db2d282a99062873106962882),(73,p 0x1b6db29282689062873106962882),(160,p 0x1b6d729282689062873105962882),(73,p 0x1b6d729282688e62873105962882),(102,p 0x36aa64a5044631848a1082),(58,p 0x356b12949118c60a1082),(102,p 0x356b12948f18c60a1082)] ?_
  decide +kernel

theorem step2834 : Forces 14 118 8 [1,0,0,0,6,7,0,4,0,0,0,2,3] [] Required := by
  refine priced 10002 [(544,p 0x1b6db35282a49cc24e52269a3082),(214,p 0x1b6d529282641cc20e51a5922082),(229,p 0x1b6d529282241cc20e51648e1882),(200,p 0xdaa99294111ce61238e1882),(72,p 0x6ca52838a1082),(386,p 0x38a1082)] ?_
  decide +kernel

theorem step2835 : Forces 14 118 8 [1,0,0,0,6,0,7,4,0,0,0,2,3] [] Required := by
  refine priced 10003 [(227,p 0x1b6db352814939324c5226962882),(228,p 0x1b6db312814939324c5226962882),(681,p 0x1b6d5292812939120c5165922082),(114,p 0xdaa992940f18c51638e1882),(114,p 0x36aa64a5018c61638e1882)] ?_
  decide +kernel

theorem step2836 : Forces 14 118 8 [1,0,0,0,6,0,0,4,7,0,0,2,3] [] Required := by
  refine priced 10002 [(188,p 0x1b6cd5246a9055324c52679a3082),(62,p 0x1b6cd5246a9055324c5226962882),(438,p 0x1b6cd5246a9055324c51e6962882),(62,p 0x1b6cd5245a9055324c51e6962882),(375,p 0x3652944cd18c51638e1882)] ?_
  decide +kernel

theorem step2837 : Forces 14 118 8 [1,0,0,0,6,0,0,4,0,7,0,2,3] [] Required := by
  refine priced 9997 [(588,p 0x1b356a36625055320c51e6962882),(294,p 0x1b356a2a52504d120c51a5922082),(294,p 0x1b356a2a52504d120c51a58e1882),(589,p 0x38a1082)] ?_
  decide +kernel

theorem step2838 : Forces 14 118 8 [1,0,0,0,6,0,0,4,0,0,7,2,3] [] Required := by
  refine priced 10003 [(258,p 0xdb66a5055324c51e6962882),(361,p 0xdb65a504d120c51a5962882),(309,p 0xdaa4a504d120c51a58e1882),(103,p 0xda64a5044f18c51638e1882),(618,p 0xaa64a5044d18c51638e1882),(464,p 0x2a4a5244d18c51638a1082)] ?_
  decide +kernel

theorem step2839 : Forces 14 118 8 [1,0,0,0,0,6,0,4,0,0,0,2,3] [7] Required := by
  refine priced 58 [(4,p 0x36db65a5054939889e6962882),(2,p 0x36daa52504c839879a4922082),(2,p 0x36aa64a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
