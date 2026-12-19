import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13556 : Forces 14 118 10 [1,7,0,0,6,0,0,4,0,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step26037 : Forces 14 118 11 [1,7,9,0,6,0,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step26038 : Forces 14 118 11 [1,7,9,10,6,0,0,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step26039 : Forces 14 118 11 [1,7,9,0,6,10,0,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step48152 : Forces 14 118 12 [1,7,9,0,6,0,10,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step48153 : Forces 14 118 12 [1,7,9,11,6,0,10,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step48154 : Forces 14 118 12 [1,7,9,0,6,11,10,4,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step86382 : Forces 14 118 13 [1,7,9,0,6,0,10,4,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step86383 : Forces 14 118 13 [1,7,9,12,6,0,10,4,11,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step86384 : Forces 14 118 13 [1,7,9,0,6,12,10,4,11,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52922948162106)] ?_
  decide +kernel

theorem step86385 : Forces 14 118 13 [1,7,9,0,6,0,10,4,11,12,0,2,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a46ad054931488c41852082902),(1,p 0xd9ab50d5a462d04c831468a41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step86386 : Forces 14 118 13 [1,7,9,0,6,0,10,4,11,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48155 : Forces 14 118 12 [1,7,9,0,6,0,10,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step86382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86383⟩, True.intro⟩, step86384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86385⟩, step86386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86387 : Forces 14 118 13 [1,7,9,0,6,0,10,4,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step86388 : Forces 14 118 13 [1,7,9,12,6,0,10,4,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step132708 : Forces 14 118 14 [1,7,9,0,6,12,10,4,0,11,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132709 : Forces 14 118 14 [1,7,9,13,6,12,10,4,0,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step132710 : Forces 14 118 14 [1,7,9,0,6,12,10,4,13,11,0,2,3] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step132711 : Forces 14 118 14 [1,7,9,0,6,12,10,4,0,11,13,2,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step86389 : Forces 14 118 13 [1,7,9,0,6,12,10,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step132708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132710⟩, True.intro⟩, step132711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86390 : Forces 14 118 13 [1,7,9,0,6,0,10,4,12,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step86391 : Forces 14 118 13 [1,7,9,0,6,0,10,4,0,11,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48156 : Forces 14 118 12 [1,7,9,0,6,0,10,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step86387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86388⟩, True.intro⟩, step86389⟩, True.intro⟩, True.intro⟩, step86390⟩, True.intro⟩, step86391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48157 : Forces 14 118 12 [1,7,9,0,6,0,10,4,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26040 : Forces 14 118 11 [1,7,9,0,6,0,10,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step48152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48153⟩, True.intro⟩, step48154⟩, True.intro⟩, True.intro⟩, step48155⟩, step48156⟩, step48157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48158 : Forces 14 118 12 [1,7,9,0,6,0,0,4,10,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step48159 : Forces 14 118 12 [1,7,9,11,6,0,0,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step48160 : Forces 14 118 12 [1,7,9,0,6,11,0,4,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step86392 : Forces 14 118 13 [1,7,9,0,6,0,11,4,10,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step86393 : Forces 14 118 13 [1,7,9,12,6,0,11,4,10,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step86394 : Forces 14 118 13 [1,7,9,0,6,12,11,4,10,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xdaa52922948162106)] ?_
  decide +kernel

theorem step86395 : Forces 14 118 13 [1,7,9,0,6,0,11,4,10,12,0,2,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a46ad054931488c41852082902),(1,p 0xd9ab50d5a462d04c831468a41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step86396 : Forces 14 118 13 [1,7,9,0,6,0,11,4,10,0,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48161 : Forces 14 118 12 [1,7,9,0,6,0,11,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step86392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86393⟩, True.intro⟩, step86394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86395⟩, step86396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48162 : Forces 14 118 12 [1,7,9,0,6,0,0,4,10,11,0,2,3] [] Required := by
  refine priced 10005 [(348,p 0x366ad435691ab41554931488c41862083102),(87,p 0x366ad435691ab41554931478c41852082902),(435,p 0x366ad4356918b4154c831468a41852082902),(260,p 0x4463182108)] ?_
  decide +kernel

theorem step48163 : Forces 14 118 12 [1,7,9,0,6,0,0,4,10,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26041 : Forces 14 118 11 [1,7,9,0,6,0,0,4,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step48158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48159⟩, True.intro⟩, step48160⟩, step48161⟩, True.intro⟩, True.intro⟩, step48162⟩, step48163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48164 : Forces 14 118 12 [1,7,9,0,6,0,0,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step48165 : Forces 14 118 12 [1,7,9,11,6,0,0,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step48166 : Forces 14 118 12 [1,7,9,0,6,11,0,4,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step86397 : Forces 14 118 13 [1,7,9,0,6,0,11,4,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step86398 : Forces 14 118 13 [1,7,9,12,6,0,11,4,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step132712 : Forces 14 118 14 [1,7,9,0,6,12,11,4,0,10,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132713 : Forces 14 118 14 [1,7,9,13,6,12,11,4,0,10,0,2,3] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step132714 : Forces 14 118 14 [1,7,9,0,6,12,11,4,13,10,0,2,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step132715 : Forces 14 118 14 [1,7,9,0,6,12,11,4,0,10,13,2,3] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step86399 : Forces 14 118 13 [1,7,9,0,6,12,11,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step132712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132714⟩, True.intro⟩, step132715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86400 : Forces 14 118 13 [1,7,9,0,6,0,11,4,12,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step86401 : Forces 14 118 13 [1,7,9,0,6,0,11,4,0,10,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step48167 : Forces 14 118 12 [1,7,9,0,6,0,11,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step86397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86398⟩, True.intro⟩, step86399⟩, True.intro⟩, True.intro⟩, step86400⟩, True.intro⟩, step86401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48168 : Forces 14 118 12 [1,7,9,0,6,0,0,4,11,10,0,2,3] [] Required := by
  refine priced 10005 [(348,p 0x366ad435691ab41554931488c41862083102),(87,p 0x366ad435691ab41554931478c41852082902),(435,p 0x366ad4356918b4154c831468a41852082902),(260,p 0x4463182108)] ?_
  decide +kernel

theorem step48169 : Forces 14 118 12 [1,7,9,0,6,0,0,4,0,10,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step26042 : Forces 14 118 11 [1,7,9,0,6,0,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step48164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48165⟩, True.intro⟩, step48166⟩, step48167⟩, True.intro⟩, step48168⟩, True.intro⟩, step48169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26043 : Forces 14 118 11 [1,7,9,0,6,0,0,4,0,0,10,2,3] [] Required := by
  refine priced 2 [(1,p 0x2e99294113463142908)] ?_
  decide +kernel

theorem step13557 : Forces 14 118 10 [1,7,9,0,6,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step26037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26038⟩, True.intro⟩, step26039⟩, step26040⟩, True.intro⟩, step26041⟩, step26042⟩, step26043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13558 : Forces 14 118 10 [1,7,0,9,6,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 10003 [(90,p 0xdb6d9a94154c9314418834618830c2),(451,p 0xdb6d9a94154c8314418834518828c2),(90,p 0xdb6a949413448314398834518828c2),(270,p 0xdb6a94941344831439882c518828c2),(90,p 0xdb6a94941344731431882c518828c2),(270,p 0x36aa64a5044631818c6)] ?_
  decide +kernel

theorem step26044 : Forces 14 118 11 [1,7,0,0,6,9,0,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step48170 : Forces 14 118 12 [1,7,10,0,6,9,0,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step48171 : Forces 14 118 12 [1,7,10,11,6,9,0,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step48172 : Forces 14 118 12 [1,7,10,0,6,9,11,4,0,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step48173 : Forces 14 118 12 [1,7,10,0,6,9,0,4,11,0,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step86402 : Forces 14 118 13 [1,7,10,0,6,9,0,4,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86403 : Forces 14 118 13 [1,7,10,12,6,9,0,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step86404 : Forces 14 118 13 [1,7,10,0,6,9,12,4,0,11,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x1b356a366a50292714930a49488e41862083102),(463,p 0x6cd5a8a94940949c68a41842082102),(648,p 0x1b356a2a52502527162906)] ?_
  decide +kernel

theorem step86405 : Forces 14 118 13 [1,7,10,0,6,9,0,4,12,11,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0x1b356a1ab48d5a0a94730939478c41862083102),(435,p 0x1b356a1ab48c5a0a92730839468c41852082902),(869,p 0x39ce)] ?_
  decide +kernel

theorem step86406 : Forces 14 118 13 [1,7,10,0,6,9,0,4,0,11,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48174 : Forces 14 118 12 [1,7,10,0,6,9,0,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step86402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86403⟩, True.intro⟩, True.intro⟩, step86404⟩, True.intro⟩, step86405⟩, True.intro⟩, step86406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48175 : Forces 14 118 12 [1,7,10,0,6,9,0,4,0,0,11,2,3] [] Required := by
  refine priced 2 [(1,p 0x2e992940839c2908)] ?_
  decide +kernel

theorem step26045 : Forces 14 118 11 [1,7,10,0,6,9,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step48170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48171⟩, True.intro⟩, True.intro⟩, step48172⟩, True.intro⟩, step48173⟩, step48174⟩, step48175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26046 : Forces 14 118 11 [1,7,0,10,6,9,0,4,0,0,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6db6cd4a0a92730939441c834618830c2),(263,p 0x6db54a4a0990730839439c82c418820c2),(264,p 0x36daa52504c839839ca2c418820c2)] ?_
  decide +kernel

theorem step26047 : Forces 14 118 11 [1,7,0,0,6,9,10,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(208,p 0x6db6cd4a0524e292612929134518828c2),(417,p 0x36daa5250292712930d2c418820c2),(625,p 0x1b6d5292812938d24418820c2),(417,p 0xdaa992940b1c318818c2)] ?_
  decide +kernel

theorem step26048 : Forces 14 118 11 [1,7,0,0,6,9,0,4,10,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step48176 : Forces 14 118 12 [1,7,0,0,6,9,0,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step86407 : Forces 14 118 13 [1,7,11,0,6,9,0,4,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86408 : Forces 14 118 13 [1,7,11,12,6,9,0,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step86409 : Forces 14 118 13 [1,7,11,0,6,9,12,4,0,10,0,2,3] [] Required := by
  refine priced 9996 [(333,p 0x1b356a366a50292714930a49488e41862083102),(667,p 0x6cd5a8a94940949c68841842082102),(333,p 0xd9ab5152928162106)] ?_
  decide +kernel

theorem step86410 : Forces 14 118 13 [1,7,11,0,6,9,0,4,12,10,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0x1b356a1ab48d5a0a94730939478c41862083102),(435,p 0x1b356a1ab48c5a0a92730839468c41852082902),(869,p 0x39ce)] ?_
  decide +kernel

theorem step86411 : Forces 14 118 13 [1,7,11,0,6,9,0,4,0,10,12,2,3] [] Required := by
  refine priced 20 [(1,p 0x6cd4a0a92730939488c41862083102),(2,p 0xa92941120e6162106)] ?_
  decide +kernel

theorem step48177 : Forces 14 118 12 [1,7,11,0,6,9,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step86407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86408⟩, True.intro⟩, True.intro⟩, step86409⟩, True.intro⟩, step86410⟩, True.intro⟩, step86411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48178 : Forces 14 118 12 [1,7,0,11,6,9,0,4,0,10,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0a92730839441c834618830c2),(278,p 0x366ad46cd4a0a92730839441c834518828c2),(555,p 0x1b356a2a52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step48179 : Forces 14 118 12 [1,7,0,0,6,9,11,4,0,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step48180 : Forces 14 118 12 [1,7,0,0,6,9,0,4,11,10,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step48181 : Forces 14 118 12 [1,7,0,0,6,9,0,4,0,10,11,2,3] [] Required := by
  refine priced 10000 [(476,p 0xd9a941524e610729134518828c2),(476,p 0x5494a0890730d24318818c2),(477,p 0x5494a088e730b24318818c2),(476,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step26049 : Forces 14 118 11 [1,7,0,0,6,9,0,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step48176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48177⟩, step48178⟩, True.intro⟩, True.intro⟩, step48179⟩, True.intro⟩, step48180⟩, True.intro⟩, step48181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26050 : Forces 14 118 11 [1,7,0,0,6,9,0,4,0,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step13559 : Forces 14 118 10 [1,7,0,0,6,9,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step26044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26045⟩, step26046⟩, True.intro⟩, True.intro⟩, step26047⟩, True.intro⟩, step26048⟩, step26049⟩, step26050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26051 : Forces 14 118 11 [1,7,0,0,6,0,9,4,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step48182 : Forces 14 118 12 [1,7,10,0,6,0,9,4,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step48183 : Forces 14 118 12 [1,7,10,11,6,0,9,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step48184 : Forces 14 118 12 [1,7,10,0,6,11,9,4,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step86412 : Forces 14 118 13 [1,7,10,0,6,0,9,4,11,0,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step86413 : Forces 14 118 13 [1,7,10,12,6,0,9,4,11,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step86414 : Forces 14 118 13 [1,7,10,0,6,12,9,4,11,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step86415 : Forces 14 118 13 [1,7,10,0,6,0,9,4,11,12,0,2,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a46ad054931488c41852082902),(1,p 0xd9ab50d5a462d04c831468a41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step86416 : Forces 14 118 13 [1,7,10,0,6,0,9,4,11,0,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48185 : Forces 14 118 12 [1,7,10,0,6,0,9,4,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step86412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86413⟩, True.intro⟩, step86414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86415⟩, step86416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86417 : Forces 14 118 13 [1,7,10,0,6,0,9,4,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step86418 : Forces 14 118 13 [1,7,10,12,6,0,9,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step86419 : Forces 14 118 13 [1,7,10,0,6,12,9,4,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step86420 : Forces 14 118 13 [1,7,10,0,6,0,9,4,12,11,0,2,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a46ad054931488c41852082902),(1,p 0xd9ab50d5a462d04c831468a41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step86421 : Forces 14 118 13 [1,7,10,0,6,0,9,4,0,11,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48186 : Forces 14 118 12 [1,7,10,0,6,0,9,4,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step86417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86418⟩, True.intro⟩, step86419⟩, True.intro⟩, True.intro⟩, step86420⟩, True.intro⟩, step86421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48187 : Forces 14 118 12 [1,7,10,0,6,0,9,4,0,0,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step26052 : Forces 14 118 11 [1,7,10,0,6,0,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step48182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48183⟩, True.intro⟩, step48184⟩, True.intro⟩, True.intro⟩, step48185⟩, step48186⟩, step48187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26053 : Forces 14 118 11 [1,7,0,10,6,0,9,4,0,0,0,2,3] [] Required := by
  refine priced 10005 [(583,p 0x6db6cc4a0524e4c8314418834518828c2),(161,p 0x6db54a4a04a4e4c831439882c518828c2),(97,p 0x6db54a4a04a4e44831431882c518828c2),(98,p 0x6db54a4a04a4e44731431882c518828c2),(97,p 0x6db54a4a04a4e44731431882c418820c2),(291,p 0xdaa992940631818c6)] ?_
  decide +kernel

theorem step26054 : Forces 14 118 11 [1,7,0,0,6,10,9,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(208,p 0x6db6cd4a0524e292612929134518828c2),(417,p 0x36daa5250292712930d2c418820c2),(625,p 0x1b6d5292812938d24418820c2),(417,p 0xdaa992940b1c318818c2)] ?_
  decide +kernel

theorem step26055 : Forces 14 118 11 [1,7,0,0,6,0,9,4,10,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x6db35491aa40a51c992629134518828c2),(666,p 0x1b54a52478c628b24318818c2)] ?_
  decide +kernel

theorem step48188 : Forces 14 118 12 [1,7,0,0,6,0,9,4,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step86422 : Forces 14 118 13 [1,7,11,0,6,0,9,4,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step86423 : Forces 14 118 13 [1,7,11,12,6,0,9,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step86424 : Forces 14 118 13 [1,7,11,0,6,12,9,4,0,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step86425 : Forces 14 118 13 [1,7,11,0,6,0,9,4,12,10,0,2,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a46ad054931488c41852082902),(1,p 0xd9ab50d5a462d04c831468a41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step86426 : Forces 14 118 13 [1,7,11,0,6,0,9,4,0,10,12,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x54a4a04a4e44831458a41842082102),(1428,p 0x99294063182108)] ?_
  decide +kernel

theorem step48189 : Forces 14 118 12 [1,7,11,0,6,0,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step86422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86423⟩, True.intro⟩, step86424⟩, True.intro⟩, True.intro⟩, step86425⟩, True.intro⟩, step86426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48190 : Forces 14 118 12 [1,7,0,11,6,0,9,4,0,10,0,2,3] [] Required := by
  refine priced 10003 [(500,p 0x366ad46cd4a0524e4c8314418834518828c2),(167,p 0x366ad454a4a0524e44831431882c518828c2),(333,p 0x366ad454a4a04a4e44831431882c418820c2),(167,p 0x366ad454a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step48191 : Forces 14 118 12 [1,7,0,0,6,11,9,4,0,10,0,2,3] [] Required := by
  refine priced 10004 [(152,p 0x366ad46cd4a0524e292612929134518828c2),(909,p 0xd9ab515292814938d2c418820c2),(151,p 0xd9ab515292812938d24418820c2),(303,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step48192 : Forces 14 118 12 [1,7,0,0,6,0,9,4,11,10,0,2,3] [] Required := by
  refine priced 5001 [(58,p 0x366ad435691ab40c59ca92629134518828c2),(291,p 0x1b356a1ab48d5a0a92629134518828c2),(58,p 0x1b356a1ab48d5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step48193 : Forces 14 118 12 [1,7,0,0,6,0,9,4,0,10,11,2,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step26056 : Forces 14 118 11 [1,7,0,0,6,0,9,4,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step48188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48189⟩, step48190⟩, True.intro⟩, step48191⟩, True.intro⟩, True.intro⟩, step48192⟩, True.intro⟩, step48193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26057 : Forces 14 118 11 [1,7,0,0,6,0,9,4,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a5218c61218c6)] ?_
  decide +kernel

theorem step13560 : Forces 14 118 10 [1,7,0,0,6,0,9,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step26051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26052⟩, step26053⟩, True.intro⟩, step26054⟩, True.intro⟩, True.intro⟩, step26055⟩, step26056⟩, step26057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13561 : Forces 14 118 10 [1,7,0,0,6,0,0,4,9,0,0,2,3] [] Required := by
  refine priced 9997 [(208,p 0xdb66a9235482a992628f34518828c2),(625,p 0xdb66a922d482a992628f34518828c2),(417,p 0x1b294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step26058 : Forces 14 118 11 [1,7,0,0,6,0,0,4,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step48194 : Forces 14 118 12 [1,7,10,0,6,0,0,4,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step48195 : Forces 14 118 12 [1,7,10,11,6,0,0,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step48196 : Forces 14 118 12 [1,7,10,0,6,11,0,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step86427 : Forces 14 118 13 [1,7,10,0,6,0,11,4,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step86428 : Forces 14 118 13 [1,7,10,12,6,0,11,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step86429 : Forces 14 118 13 [1,7,10,0,6,12,11,4,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step86430 : Forces 14 118 13 [1,7,10,0,6,0,11,4,12,9,0,2,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a46ad054931488c41852082902),(1,p 0xd9ab50d5a462d04c831468a41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step86431 : Forces 14 118 13 [1,7,10,0,6,0,11,4,0,9,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step48197 : Forces 14 118 12 [1,7,10,0,6,0,11,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step86427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86428⟩, True.intro⟩, step86429⟩, True.intro⟩, True.intro⟩, step86430⟩, True.intro⟩, step86431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48198 : Forces 14 118 12 [1,7,10,0,6,0,0,4,11,9,0,2,3] [] Required := by
  refine priced 10005 [(348,p 0x366ad435691ab41554931488c41862083102),(87,p 0x366ad435691ab41554931478c41852082902),(435,p 0x366ad4356918b4154c831468a41852082902),(260,p 0x4463182108)] ?_
  decide +kernel

theorem step48199 : Forces 14 118 12 [1,7,10,0,6,0,0,4,0,9,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x2a4a5044f18c5162106)] ?_
  decide +kernel

theorem step26059 : Forces 14 118 11 [1,7,10,0,6,0,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step48194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48195⟩, True.intro⟩, step48196⟩, step48197⟩, True.intro⟩, step48198⟩, True.intro⟩, step48199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26060 : Forces 14 118 11 [1,7,0,10,6,0,0,4,0,9,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x6cd5a8d9894154c8314418834518828c2),(1,p 0x6cd5a8a94941344731431882c418820c2)] ?_
  decide +kernel

theorem step48200 : Forces 14 118 12 [1,7,0,0,6,10,0,4,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step86432 : Forces 14 118 13 [1,7,11,0,6,10,0,4,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86433 : Forces 14 118 13 [1,7,11,12,6,10,0,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step86434 : Forces 14 118 13 [1,7,11,0,6,10,12,4,0,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step86435 : Forces 14 118 13 [1,7,11,0,6,10,0,4,12,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step86436 : Forces 14 118 13 [1,7,11,0,6,10,0,4,0,9,12,2,3] [] Required := by
  refine priced 20 [(1,p 0x6cd4a0a92730939488c41862083102),(2,p 0xa92941120e6162106)] ?_
  decide +kernel

theorem step48201 : Forces 14 118 12 [1,7,11,0,6,10,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step86432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86433⟩, True.intro⟩, True.intro⟩, step86434⟩, True.intro⟩, step86435⟩, True.intro⟩, step86436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48202 : Forces 14 118 12 [1,7,0,11,6,10,0,4,0,9,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0a92730839441c834618830c2),(278,p 0x366ad46cd4a0a92730839441c834518828c2),(555,p 0x1b356a2a52504c839841ca2c418820c2)] ?_
  decide +kernel

theorem step48203 : Forces 14 118 12 [1,7,0,0,6,10,11,4,0,9,0,2,3] [] Required := by
  refine priced 10004 [(152,p 0x366ad46cd4a0524e292612929134518828c2),(909,p 0xd9ab515292814938d2c418820c2),(151,p 0xd9ab515292812938d24418820c2),(303,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step48204 : Forces 14 118 12 [1,7,0,0,6,10,0,4,11,9,0,2,3] [] Required := by
  refine priced 9997 [(625,p 0x366ad435691ab41528e612729134518828c2),(208,p 0x366ad435691ab41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step48205 : Forces 14 118 12 [1,7,0,0,6,10,0,4,0,9,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step26061 : Forces 14 118 11 [1,7,0,0,6,10,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step48200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48201⟩, step48202⟩, True.intro⟩, True.intro⟩, step48203⟩, True.intro⟩, step48204⟩, True.intro⟩, step48205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48206 : Forces 14 118 12 [1,7,0,0,6,0,10,4,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step86437 : Forces 14 118 13 [1,7,11,0,6,0,10,4,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step86438 : Forces 14 118 13 [1,7,11,12,6,0,10,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step86439 : Forces 14 118 13 [1,7,11,0,6,12,10,4,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step86440 : Forces 14 118 13 [1,7,11,0,6,0,10,4,12,9,0,2,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a46ad054931488c41852082902),(1,p 0xd9ab50d5a462d04c831468a41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step86441 : Forces 14 118 13 [1,7,11,0,6,0,10,4,0,9,12,2,3] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step48207 : Forces 14 118 12 [1,7,11,0,6,0,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step86437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86438⟩, True.intro⟩, step86439⟩, True.intro⟩, True.intro⟩, step86440⟩, True.intro⟩, step86441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48208 : Forces 14 118 12 [1,7,0,11,6,0,10,4,0,9,0,2,3] [] Required := by
  refine priced 10003 [(500,p 0x366ad46cd4a0524e4c8314418834518828c2),(167,p 0x366ad454a4a0524e44831431882c518828c2),(333,p 0x366ad454a4a04a4e44831431882c418820c2),(167,p 0x366ad454a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step48209 : Forces 14 118 12 [1,7,0,0,6,11,10,4,0,9,0,2,3] [] Required := by
  refine priced 10004 [(152,p 0x366ad46cd4a0524e292612929134518828c2),(909,p 0xd9ab515292814938d2c418820c2),(151,p 0xd9ab515292812938d24418820c2),(303,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step48210 : Forces 14 118 12 [1,7,0,0,6,0,10,4,11,9,0,2,3] [] Required := by
  refine priced 5001 [(58,p 0x366ad435691ab40c59ca92629134518828c2),(291,p 0x1b356a1ab48d5a0a92629134518828c2),(58,p 0x1b356a1ab48d5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step48211 : Forces 14 118 12 [1,7,0,0,6,0,10,4,0,9,11,2,3] [] Required := by
  refine priced 10000 [(294,p 0xd9a940a49c99062912c518828c2),(882,p 0x5494a088c628b24318818c2),(295,p 0x5494a078c628b24318818c2),(882,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step26062 : Forces 14 118 11 [1,7,0,0,6,0,10,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step48206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48207⟩, step48208⟩, True.intro⟩, step48209⟩, True.intro⟩, True.intro⟩, step48210⟩, True.intro⟩, step48211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26063 : Forces 14 118 11 [1,7,0,0,6,0,0,4,10,9,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a86ad235682aa92628f34518828c2),(454,p 0x6cd5a86ad22d682a990628f34518828c2)] ?_
  decide +kernel

theorem step26064 : Forces 14 118 11 [1,7,0,0,6,0,0,4,0,9,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step13562 : Forces 14 118 10 [1,7,0,0,6,0,0,4,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step26058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26059⟩, step26060⟩, True.intro⟩, step26061⟩, step26062⟩, True.intro⟩, step26063⟩, True.intro⟩, step26064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13563 : Forces 14 118 10 [1,7,0,0,6,0,0,4,0,0,9,2,3] [] Required := by
  refine priced 10004 [(227,p 0x6db35282a992629134518828c2),(228,p 0x6db35282a990629134518828c2),(227,p 0x65325282278c628b1c318818c2),(1363,p 0x5d325282268c628b1c318818c2),(682,p 0x2a4a5244d18c51618c6)] ?_
  decide +kernel

theorem step6426 : Forces 14 118 9 [1,7,0,0,6,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step13556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13557⟩, step13558⟩, True.intro⟩, step13559⟩, step13560⟩, True.intro⟩, step13561⟩, step13562⟩, step13563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2831 : Forces 14 118 8 [1,7,0,0,6,0,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step6426
  decide +kernel

end Pure14L118
