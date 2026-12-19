import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step512 : Forces 13 101 5 [1,0,0,0,2,0,0,3,0,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0xcb2cb262504d320c51e5962882),(1,p 0xcb2cb24a504d11cc51a4922082),(1,p 0xcb2ca64a5044f18c51638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step513 : Forces 13 101 5 [1,4,0,0,2,0,0,3,0,0,0,0] [] Required := by
  refine priced 10000 [(833,p 0x659659312826990628f2c518828c2),(834,p 0x65965325282278c628b1c318818c2),(3333,p 0x6318)] ?_
  decide +kernel

theorem step514 : Forces 13 101 5 [1,0,4,0,2,0,0,3,0,0,0,0] [] Required := by
  refine priced 10000 [(278,p 0x65965931282a992628f1883162882),(278,p 0x65965931282a890628f1883162882),(277,p 0x65965931282a890628d1883162882),(556,p 0x196594c94a089e398a14840e1882),(555,p 0x192d6b0a1082)] ?_
  decide +kernel

theorem step515 : Forces 13 101 5 [1,0,0,4,2,0,0,3,0,0,0,0] [] Required := by
  refine priced 10000 [(278,p 0x65965931282a99262873106962882),(278,p 0x65965931282a89062873106962882),(277,p 0x65965931282a89062863106962882),(556,p 0x32cb299294113c731438e1882),(555,p 0x192d6b0a1082)] ?_
  decide +kernel

theorem step516 : Forces 13 101 5 [1,0,0,0,2,4,0,3,0,0,0,0] [] Required := by
  refine priced 10000 [(345,p 0x65965931282a51cc20e52269a3082),(345,p 0x65965931282649cc20e51a6922082),(344,p 0x65965729282241cc1ce51a4922082),(345,p 0x32cb2992941120e61238e1882),(1035,p 0x64b5ac1084),(345,p 0x325ad6)] ?_
  decide +kernel

theorem step517 : Forces 13 101 5 [1,0,0,0,2,0,4,3,0,0,0,0] [] Required := by
  refine priced 10000 [(278,p 0x659659312814939324c51e6962882),(278,p 0x659659312814939120c51e6962882),(277,p 0x659659312814939120c51a6962882),(556,p 0x32cb2992940f1cc51638e1882),(555,p 0x192d6b0a1082)] ?_
  decide +kernel

theorem step518 : Forces 13 101 5 [1,0,0,0,2,0,0,3,4,0,0,0] [] Required := by
  refine priced 10001 [(187,p 0x65964c52462905d324c51e79a2882),(234,p 0x65964c52462905d324c51e69a2882),(46,p 0x65964c52462905d324c51e6962882),(234,p 0x65964c524629055324c51e6962882),(140,p 0x32cb262924cf1cc5165962882),(280,p 0x32cb262923cf1cc51638e1882),(94,p 0xc98b58739c38e1882),(537,p 0x19316b0a1082),(141,p 0x192d6b0a1082)] ?_
  decide +kernel

theorem step519 : Forces 13 101 5 [1,0,0,0,2,0,0,3,0,4,0,0] [] Required := by
  refine priced 10000 [(278,p 0x659316a32625055324c51e6962882),(278,p 0x659316a32625055120c51e6962882),(277,p 0x659316a32625055120c51a6962882),(556,p 0x659316a264a5044f1cc51638e1882),(555,p 0x192d6b0a1082)] ?_
  decide +kernel

theorem step520 : Forces 13 101 5 [1,0,0,0,2,0,0,3,0,0,4,0] [] Required := by
  refine priced 10000 [(213,p 0x64c62ccb262505d324c52269a3082),(213,p 0x64c62ccb262505d324c5226962882),(212,p 0x64c62ccb2625055320c51e6962882),(213,p 0x64c62cca64a5044f18c51638e1882),(851,p 0x64c62cca64a5044d18c51638e1882),(107,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1758 : Forces 13 101 6 [1,0,0,0,2,0,0,3,0,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d320c51e5962882),(1,p 0x32cb24a504d11cc51a4922082),(1,p 0x32ca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step11607 : Forces 13 101 8 [1,5,0,0,2,0,0,3,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step11608 : Forces 13 101 8 [1,5,7,0,2,0,0,3,0,0,0,4] [] Required := by
  refine priced 10004 [(455,p 0xcb2c98941544831468c41852082902),(454,p 0xcb2c96941344831468a41852082902),(152,p 0xcb2a94941344831468a41852082902),(1060,p 0x195494a489a318a)] ?_
  decide +kernel

theorem step11609 : Forces 13 101 8 [1,5,0,7,2,0,0,3,0,0,0,4] [] Required := by
  refine priced 10002 [(175,p 0xcb2c9894174c8314418834618830c2),(176,p 0xcb2c9894154c8314418834618830c2),(409,p 0xcb2c98941544831441882c518828c2),(176,p 0xcb2c96941544831441882c518828c2),(58,p 0xcb2b94941134631431882c518828c2)] ?_
  decide +kernel

theorem step11610 : Forces 13 101 8 [1,5,0,0,2,7,0,3,0,0,0,4] [] Required := by
  refine priced 10002 [(455,p 0xcb2c98941524e612729134618830c2),(227,p 0xcb2c98941524e612728d34618830c2),(454,p 0xcb2a94941120e60e728b1c318818c2),(455,p 0x5ca52818c6),(454,p 0x2e5294)] ?_
  decide +kernel

theorem step11611 : Forces 13 101 8 [1,5,0,0,2,0,7,3,0,0,0,4] [] Required := by
  refine priced 10001 [(714,p 0xcb2c98940b49c992629134518828c2),(143,p 0xcb2a92940949c890628d2c518828c2),(72,p 0x6594c94a0890628b1c318818c2),(1357,p 0x64a52818c6)] ?_
  decide +kernel

theorem step11612 : Forces 13 101 8 [1,5,0,0,2,0,0,3,7,0,0,4] [] Required := by
  refine priced 10002 [(236,p 0xcb2629231482ea92628f34618830c2),(40,p 0xcb2629231482ea92628d34618828c2),(236,p 0xcb2629231482a992628d34618828c2),(433,p 0xcb2629231482a990628d2c518828c2),(79,p 0xc5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step25609 : Forces 13 101 9 [1,5,0,0,2,0,0,3,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step25610 : Forces 13 101 9 [1,5,8,0,2,0,0,3,0,7,0,4] [] Required := by
  refine priced 9998 [(72,p 0x64c5a8c9894174c931488c41862083102),(575,p 0x64c5a8c98941544831468c41852082902),(72,p 0x64c5a8c96941544831468a41852082902),(288,p 0x64c5a8b94941344831468a41852082902),(935,p 0xc96b5094a489a318a)] ?_
  decide +kernel

theorem step25611 : Forces 13 101 9 [1,5,0,8,2,0,0,3,0,7,0,4] [] Required := by
  refine priced 10002 [(256,p 0x64c5a8c9894154c8314418834618830c2),(513,p 0x64c5a8c98941544831441882c518828c2),(257,p 0x64c5a8c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step25612 : Forces 13 101 9 [1,5,0,0,2,8,0,3,0,7,0,4] [] Required := by
  refine priced 10002 [(529,p 0x64c5a8c98941728e614729134618830c2),(59,p 0x64c5a8c98941324e610729134618830c2),(118,p 0x64c5a8c98941324e610728f2c518828c2),(59,p 0x64c5a8b94941120e610728f2c518828c2),(1353,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step25613 : Forces 13 101 9 [1,5,0,0,2,0,8,3,0,7,0,4] [] Required := by
  refine priced 10002 [(192,p 0x64c5a8c98940b49c992629134518828c2),(577,p 0x64c5a8c96940a49c890628d2c518828c2),(193,p 0x64c5a8b94940949c890628d2c518828c2),(384,p 0x3262d45494a0890628b1c318818c2)] ?_
  decide +kernel

theorem step25614 : Forces 13 101 9 [1,5,0,0,2,0,0,3,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step56521 : Forces 13 101 10 [1,5,0,0,2,0,0,3,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step56522 : Forces 13 101 10 [1,5,9,0,2,0,0,3,0,7,8,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step56523 : Forces 13 101 10 [1,5,0,9,2,0,0,3,0,7,8,4] [] Required := by
  refine priced 9 [(1,p 0xc98941344831441882c518828c2)] ?_
  decide +kernel

theorem step108526 : Forces 13 101 11 [1,5,0,0,2,9,0,3,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step108527 : Forces 13 101 11 [1,5,10,0,2,9,0,3,0,7,8,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step108528 : Forces 13 101 11 [1,5,0,10,2,9,0,3,0,7,8,4] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step108529 : Forces 13 101 11 [1,5,0,0,2,9,10,3,0,7,8,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step108530 : Forces 13 101 11 [1,5,0,0,2,9,0,3,10,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step56524 : Forces 13 101 10 [1,5,0,0,2,9,0,3,0,7,8,4] [] Required := by
  refine splitGap ?_ step108526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108527⟩, step108528⟩, True.intro⟩, True.intro⟩, step108529⟩, True.intro⟩, step108530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56525 : Forces 13 101 10 [1,5,0,0,2,0,9,3,0,7,8,4] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step56526 : Forces 13 101 10 [1,5,0,0,2,0,0,3,9,7,8,4] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step25615 : Forces 13 101 9 [1,5,0,0,2,0,0,3,0,7,8,4] [] Required := by
  refine splitGap ?_ step56521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56522⟩, step56523⟩, True.intro⟩, step56524⟩, step56525⟩, True.intro⟩, step56526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11613 : Forces 13 101 8 [1,5,0,0,2,0,0,3,0,7,0,4] [] Required := by
  refine splitGap ?_ step25609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25610⟩, step25611⟩, True.intro⟩, step25612⟩, step25613⟩, True.intro⟩, step25614⟩, True.intro⟩, step25615⟩, True.intro⟩
  decide +kernel

theorem step25616 : Forces 13 101 9 [1,5,0,0,2,0,0,3,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step56527 : Forces 13 101 10 [1,5,8,0,2,0,0,3,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step56528 : Forces 13 101 10 [1,5,8,9,2,0,0,3,0,0,7,4] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step56529 : Forces 13 101 10 [1,5,8,0,2,9,0,3,0,0,7,4] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step108531 : Forces 13 101 11 [1,5,8,0,2,0,9,3,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step108532 : Forces 13 101 11 [1,5,8,10,2,0,9,3,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step108533 : Forces 13 101 11 [1,5,8,0,2,10,9,3,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step108534 : Forces 13 101 11 [1,5,8,0,2,0,9,3,10,0,7,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step108535 : Forces 13 101 11 [1,5,8,0,2,0,9,3,0,10,7,4] [] Required := by
  refine priced 11 [(1,p 0x64b4a0524e44831468a41852082902),(2,p 0x4a523463142108)] ?_
  decide +kernel

theorem step56530 : Forces 13 101 10 [1,5,8,0,2,0,9,3,0,0,7,4] [] Required := by
  refine splitGap ?_ step108531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108532⟩, True.intro⟩, step108533⟩, True.intro⟩, True.intro⟩, step108534⟩, step108535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56531 : Forces 13 101 10 [1,5,8,0,2,0,0,3,9,0,7,4] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c931478a41852082902),(527,p 0x19314918a4134c831468a41852082902)] ?_
  decide +kernel

theorem step56532 : Forces 13 101 10 [1,5,8,0,2,0,0,3,0,9,7,4] [] Required := by
  refine priced 10000 [(769,p 0xc98941344831468a41852082902),(1539,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step25617 : Forces 13 101 9 [1,5,8,0,2,0,0,3,0,0,7,4] [] Required := by
  refine splitGap ?_ step56527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56528⟩, True.intro⟩, step56529⟩, step56530⟩, True.intro⟩, step56531⟩, step56532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25618 : Forces 13 101 9 [1,5,0,8,2,0,0,3,0,0,7,4] [] Required := by
  refine priced 10003 [(526,p 0x32c9894154c8314418834518828c2),(527,p 0x32c96941344731439882c518828c2),(526,p 0x294a1e318c)] ?_
  decide +kernel

theorem step25619 : Forces 13 101 9 [1,5,0,0,2,8,0,3,0,0,7,4] [] Required := by
  refine priced 9999 [(182,p 0x32c98941928e614729134618830c2),(545,p 0x32c98941524e612728f34618830c2),(182,p 0x32a92941120e610728b1c318818c2),(727,p 0xa52818c6)] ?_
  decide +kernel

theorem step25620 : Forces 13 101 9 [1,5,0,0,2,0,8,3,0,0,7,4] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step25621 : Forces 13 101 9 [1,5,0,0,2,0,0,3,8,0,7,4] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step56533 : Forces 13 101 10 [1,5,0,0,2,0,0,3,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step56534 : Forces 13 101 10 [1,5,9,0,2,0,0,3,0,8,7,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step56535 : Forces 13 101 10 [1,5,0,9,2,0,0,3,0,8,7,4] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step56536 : Forces 13 101 10 [1,5,0,0,2,9,0,3,0,8,7,4] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step108536 : Forces 13 101 11 [1,5,0,0,2,0,9,3,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step108537 : Forces 13 101 11 [1,5,10,0,2,0,9,3,0,8,7,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step108538 : Forces 13 101 11 [1,5,0,10,2,0,9,3,0,8,7,4] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step108539 : Forces 13 101 11 [1,5,0,0,2,10,9,3,0,8,7,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step108540 : Forces 13 101 11 [1,5,0,0,2,0,9,3,10,8,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step56537 : Forces 13 101 10 [1,5,0,0,2,0,9,3,0,8,7,4] [] Required := by
  refine splitGap ?_ step108536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108537⟩, step108538⟩, True.intro⟩, step108539⟩, True.intro⟩, True.intro⟩, step108540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56538 : Forces 13 101 10 [1,5,0,0,2,0,0,3,9,8,7,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step25622 : Forces 13 101 9 [1,5,0,0,2,0,0,3,0,8,7,4] [] Required := by
  refine splitGap ?_ step56533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56534⟩, step56535⟩, True.intro⟩, step56536⟩, step56537⟩, True.intro⟩, step56538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11614 : Forces 13 101 8 [1,5,0,0,2,0,0,3,0,0,7,4] [] Required := by
  refine splitGap ?_ step25616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25617⟩, step25618⟩, True.intro⟩, step25619⟩, step25620⟩, True.intro⟩, step25621⟩, step25622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4849 : Forces 13 101 7 [1,5,0,0,2,0,0,3,0,0,0,4] [] Required := by
  refine splitGap ?_ step11607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11608⟩, step11609⟩, True.intro⟩, step11610⟩, step11611⟩, True.intro⟩, step11612⟩, step11613⟩, step11614⟩, True.intro⟩
  decide +kernel

theorem step1759 : Forces 13 101 6 [1,5,0,0,2,0,0,3,0,0,0,4] [] Required := by
  refine advance 0 2 ?_ step4849
  decide +kernel

theorem step1760 : Forces 13 101 6 [1,0,5,0,2,0,0,3,0,0,0,4] [] Required := by
  refine priced 10000 [(625,p 0x1965931282a990628d1883162882),(62,p 0x196592d282a890628d1883162882),(250,p 0x19657292826890628d1483162882),(219,p 0x19655252822890628b14830e1882),(407,p 0xcae4a5244d18c50e1882)] ?_
  decide +kernel

theorem step1761 : Forces 13 101 6 [1,0,0,5,2,0,0,3,0,0,0,4] [] Required := by
  refine priced 9998 [(408,p 0x1965931282e99062883106962882),(204,p 0x1965931282a99062883106962882),(204,p 0x196592d282688c62863105922082),(408,p 0x1965525282288c62863104922082),(205,p 0xc94a50f18c60a1082),(1020,p 0xb5ac1084)] ?_
  decide +kernel

theorem step1762 : Forces 13 101 6 [1,0,0,0,2,5,0,3,0,0,0,4] [] Required := by
  refine priced 10001 [(72,p 0x1965931282a49cc24e51e79a3082),(363,p 0x1965931282a49cc24e51e69a3082),(72,p 0x1965931282649cc24e51e69a3082),(145,p 0x1965929282241cc20e51a58e1882),(73,p 0x1965725282241cc20e51a48e1882),(724,p 0x1965525282239cc1ce51a38e1882),(73,p 0x1965525281e39cc1ce51638e1882),(435,p 0x195494a438a1082)] ?_
  decide +kernel

theorem step1763 : Forces 13 101 6 [1,0,0,0,2,0,5,3,0,0,0,4] [] Required := by
  refine priced 10001 [(667,p 0x19659312816939120c5225962882),(133,p 0x19655252812939120c5165962882),(533,p 0x19655252812939120c51648e1882),(667,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step1764 : Forces 13 101 6 [1,0,0,0,2,0,0,3,5,0,0,4] [] Required := by
  refine priced 10000 [(74,p 0x1964c52462905d524c52669a3082),(148,p 0x1964c524629055324c51a6962882),(297,p 0x1964c524629055320c51a5962882),(148,p 0x1964c52462904d320c51a5962882),(370,p 0x1964c52462904d320c51a5922082),(222,p 0x18b58f18c61238e1882),(371,p 0x18b58f18c61238a1082),(222,p 0xc5ac318c10840a1082)] ?_
  decide +kernel

theorem step1765 : Forces 13 101 6 [1,0,0,0,2,0,0,3,0,5,0,4] [] Required := by
  refine priced 10000 [(588,p 0x19316a32625055120c51e6962882),(294,p 0x19316a32625055120c51a6962882),(294,p 0x19316a2a525045120c51638e1882),(295,p 0xc98b51134631438a1082),(588,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4850 : Forces 13 101 7 [1,0,0,0,2,0,0,3,0,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d320c51e5962882),(1,p 0xcb24a504d11cc51a4922082),(1,p 0xca64a5044f18c51638e1882)] ?_
  decide +kernel

theorem step25623 : Forces 13 101 9 [1,6,0,0,2,0,0,3,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step108541 : Forces 13 101 11 [1,6,8,0,2,0,0,3,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step108542 : Forces 13 101 11 [1,6,8,10,2,0,0,3,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step108543 : Forces 13 101 11 [1,6,8,0,2,10,0,3,0,0,5,4] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0a92730939488c41862083102),(2,p 0x32992940839c2908),(2,p 0x2e992940839c2108)] ?_
  decide +kernel

theorem step175109 : Forces 13 101 12 [1,6,8,0,2,0,10,3,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175110 : Forces 13 101 12 [1,6,8,11,2,0,10,3,0,0,5,4] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step175111 : Forces 13 101 12 [1,6,8,0,2,11,10,3,0,0,5,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step175112 : Forces 13 101 12 [1,6,8,0,2,0,10,3,11,0,5,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step175113 : Forces 13 101 12 [1,6,8,0,2,0,10,3,0,11,5,4] [] Required := by
  refine priced 2 [(1,p 0x264a503463142908)] ?_
  decide +kernel

theorem step108544 : Forces 13 101 11 [1,6,8,0,2,0,10,3,0,0,5,4] [] Required := by
  refine splitGap ?_ step175109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175110⟩, True.intro⟩, step175111⟩, True.intro⟩, True.intro⟩, step175112⟩, step175113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108545 : Forces 13 101 11 [1,6,8,0,2,0,0,3,10,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0x19314918a4154c931478a41852082902),(527,p 0x19314918a4134c831468a41852082902)] ?_
  decide +kernel

theorem step108546 : Forces 13 101 11 [1,6,8,0,2,0,0,3,0,10,5,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step56539 : Forces 13 101 10 [1,6,8,0,2,0,0,3,0,0,5,4] [] Required := by
  refine splitGap ?_ step108541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108542⟩, True.intro⟩, step108543⟩, step108544⟩, True.intro⟩, step108545⟩, step108546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25624 : Forces 13 101 9 [1,6,8,0,2,0,0,3,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step56539
  decide +kernel

theorem step25625 : Forces 13 101 9 [1,6,0,8,2,0,0,3,0,0,5,4] [] Required := by
  refine priced 10003 [(526,p 0x32c9894154c8314418834518828c2),(527,p 0x32c96941344731439882c518828c2),(526,p 0x294a1e318c)] ?_
  decide +kernel

theorem step25626 : Forces 13 101 9 [1,6,0,0,2,8,0,3,0,0,5,4] [] Required := by
  refine priced 9998 [(545,p 0x32c98941724e612729134618830c2),(182,p 0x32c98941524e612728d34518828c2),(182,p 0x32a94941120e610728d1c318818c2),(1091,p 0xa52818c6),(182,p 0x5294)] ?_
  decide +kernel

theorem step108547 : Forces 13 101 11 [1,6,0,0,2,0,8,3,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step263185 : Forces 13 101 13 [1,6,10,0,2,0,8,3,0,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step263186 : Forces 13 101 13 [1,6,10,12,2,0,8,3,0,0,5,4] [] Required := by
  refine priced 25 [(2,p 0x1964c4a04a4e4c83143988),(1,p 0x1954a4a04a4e4483143188)] ?_
  decide +kernel

theorem step263187 : Forces 13 101 13 [1,6,10,0,2,12,8,3,0,0,5,4] [] Required := by
  refine priced 5 [(1,p 0xca64a502527162106),(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step263188 : Forces 13 101 13 [1,6,10,0,2,0,8,3,12,0,5,4] [] Required := by
  refine priced 33 [(2,p 0xc98a48c5205a8e4c931488c41852082902),(1,p 0xc98a48c5205a8e4c931468a41852082902)] ?_
  decide +kernel

theorem step263189 : Forces 13 101 13 [1,6,10,0,2,0,8,3,0,12,5,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step175114 : Forces 13 101 12 [1,6,10,0,2,0,8,3,0,0,5,4] [] Required := by
  refine splitGap ?_ step263185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263186⟩, True.intro⟩, step263187⟩, True.intro⟩, True.intro⟩, step263188⟩, step263189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108548 : Forces 13 101 11 [1,6,10,0,2,0,8,3,0,0,5,4] [] Required := by
  refine advance 6 8 ?_ step175114
  decide +kernel

theorem step108549 : Forces 13 101 11 [1,6,0,10,2,0,8,3,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step108550 : Forces 13 101 11 [1,6,0,0,2,10,8,3,0,0,5,4] [] Required := by
  refine priced 9999 [(833,p 0xcb26250252712930f2c518828c2),(834,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step108551 : Forces 13 101 11 [1,6,0,0,2,0,8,3,10,0,5,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c99262913c518828c2)] ?_
  decide +kernel

theorem step263190 : Forces 13 101 13 [1,6,0,0,2,0,8,3,0,10,5,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step263191 : Forces 13 101 13 [1,6,12,0,2,0,8,3,0,10,5,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step263192 : Forces 13 101 13 [1,6,0,12,2,0,8,3,0,10,5,4] [] Required := by
  refine priced 9998 [(241,p 0x64c4a0624e4c8314418834518828c2),(241,p 0x64c4a05a4e44831441882c518828c2),(361,p 0x64a4a04a4e44831441882c518828c2),(241,p 0x64a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step263193 : Forces 13 101 13 [1,6,0,0,2,12,8,3,0,10,5,4] [] Required := by
  refine priced 5002 [(278,p 0x3262502d2712930f2c518828c2),(833,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step263194 : Forces 13 101 13 [1,6,0,0,2,0,8,3,12,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step175115 : Forces 13 101 12 [1,6,0,0,2,0,8,3,0,10,5,4] [] Required := by
  refine splitGap ?_ step263190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263191⟩, step263192⟩, True.intro⟩, step263193⟩, True.intro⟩, True.intro⟩, step263194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108552 : Forces 13 101 11 [1,6,0,0,2,0,8,3,0,10,5,4] [] Required := by
  refine advance 6 8 ?_ step175115
  decide +kernel

theorem step56540 : Forces 13 101 10 [1,6,0,0,2,0,8,3,0,0,5,4] [] Required := by
  refine splitGap ?_ step108547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108548⟩, step108549⟩, True.intro⟩, step108550⟩, True.intro⟩, True.intro⟩, step108551⟩, step108552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25627 : Forces 13 101 9 [1,6,0,0,2,0,8,3,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step56540
  decide +kernel

theorem step25628 : Forces 13 101 9 [1,6,0,0,2,0,0,3,8,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d34518828c2)] ?_
  decide +kernel

theorem step108553 : Forces 13 101 11 [1,6,0,0,2,0,0,3,0,8,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step108554 : Forces 13 101 11 [1,6,10,0,2,0,0,3,0,8,5,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step108555 : Forces 13 101 11 [1,6,0,10,2,0,0,3,0,8,5,4] [] Required := by
  refine priced 11 [(1,p 0xc9894154c8314418834518828c2)] ?_
  decide +kernel

theorem step175116 : Forces 13 101 12 [1,6,0,0,2,10,0,3,0,8,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step175117 : Forces 13 101 12 [1,6,11,0,2,10,0,3,0,8,5,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step175118 : Forces 13 101 12 [1,6,0,11,2,10,0,3,0,8,5,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step175119 : Forces 13 101 12 [1,6,0,0,2,10,11,3,0,8,5,4] [] Required := by
  refine priced 10001 [(1429,p 0xa94940d1c318818c2),(1428,p 0x992940b1c318818c2),(1429,p 0x25291618c6)] ?_
  decide +kernel

theorem step175120 : Forces 13 101 12 [1,6,0,0,2,10,0,3,11,8,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step108556 : Forces 13 101 11 [1,6,0,0,2,10,0,3,0,8,5,4] [] Required := by
  refine splitGap ?_ step175116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175117⟩, step175118⟩, True.intro⟩, True.intro⟩, step175119⟩, True.intro⟩, step175120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108557 : Forces 13 101 11 [1,6,0,0,2,0,10,3,0,8,5,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step108558 : Forces 13 101 11 [1,6,0,0,2,0,0,3,10,8,5,4] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step56541 : Forces 13 101 10 [1,6,0,0,2,0,0,3,0,8,5,4] [] Required := by
  refine splitGap ?_ step108553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108554⟩, step108555⟩, True.intro⟩, step108556⟩, step108557⟩, True.intro⟩, step108558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25629 : Forces 13 101 9 [1,6,0,0,2,0,0,3,0,8,5,4] [] Required := by
  refine advance 10 12 ?_ step56541
  decide +kernel

theorem step11615 : Forces 13 101 8 [1,6,0,0,2,0,0,3,0,0,5,4] [] Required := by
  refine splitGap ?_ step25623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25624⟩, step25625⟩, True.intro⟩, step25626⟩, step25627⟩, True.intro⟩, step25628⟩, step25629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4851 : Forces 13 101 7 [1,6,0,0,2,0,0,3,0,0,5,4] [] Required := by
  refine advance 0 2 ?_ step11615
  decide +kernel

theorem step11616 : Forces 13 101 8 [1,0,6,0,2,0,0,3,0,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step108559 : Forces 13 101 11 [1,7,6,0,2,0,0,3,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step108560 : Forces 13 101 11 [1,7,6,10,2,0,0,3,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step108561 : Forces 13 101 11 [1,7,6,0,2,10,0,3,0,0,5,4] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0a92730939488c41862083102),(2,p 0x32992940839c2908),(2,p 0x2e992940839c2108)] ?_
  decide +kernel

theorem step108562 : Forces 13 101 11 [1,7,6,0,2,0,10,3,0,0,5,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step108563 : Forces 13 101 11 [1,7,6,0,2,0,0,3,10,0,5,4] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step108564 : Forces 13 101 11 [1,7,6,0,2,0,0,3,0,10,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x264a5044d18c5162106),(1667,p 0x4c94a089a318a)] ?_
  decide +kernel

theorem step56542 : Forces 13 101 10 [1,7,6,0,2,0,0,3,0,0,5,4] [] Required := by
  refine splitGap ?_ step108559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108560⟩, True.intro⟩, step108561⟩, step108562⟩, True.intro⟩, step108563⟩, step108564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25630 : Forces 13 101 9 [1,7,6,0,2,0,0,3,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step56542
  decide +kernel

theorem step11617 : Forces 13 101 8 [1,7,6,0,2,0,0,3,0,0,5,4] [] Required := by
  refine advance 0 2 ?_ step25630
  decide +kernel

theorem step11618 : Forces 13 101 8 [1,0,6,7,2,0,0,3,0,0,5,4] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11619 : Forces 13 101 8 [1,0,6,0,2,7,0,3,0,0,5,4] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step11620 : Forces 13 101 8 [1,0,6,0,2,0,7,3,0,0,5,4] [] Required := by
  refine priced 10000 [(429,p 0x32c98940c49c992629120831a3082),(285,p 0x32c98940c49c992628f1883162882),(1429,p 0x294a0a1082),(286,p 0xa1082)] ?_
  decide +kernel

theorem step11621 : Forces 13 101 8 [1,0,6,0,2,0,0,3,7,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step11622 : Forces 13 101 8 [1,0,6,0,2,0,0,3,0,7,5,4] [] Required := by
  refine priced 10001 [(686,p 0x1931282a890628d1883162882),(98,p 0x1931282a890628d1883122082),(589,p 0x1525282288e628b14830e1882),(392,p 0x4a5244d18c50e1882)] ?_
  decide +kernel

theorem step4852 : Forces 13 101 7 [1,0,6,0,2,0,0,3,0,0,5,4] [] Required := by
  refine splitGap ?_ step11616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11617⟩, True.intro⟩, step11618⟩, True.intro⟩, step11619⟩, step11620⟩, True.intro⟩, step11621⟩, step11622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4853 : Forces 13 101 7 [1,0,0,6,2,0,0,3,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x65931282a89062883106962882)] ?_
  decide +kernel

theorem step4854 : Forces 13 101 7 [1,0,0,0,2,6,0,3,0,0,5,4] [] Required := by
  refine priced 10008 [(149,p 0x65931283259cc2ce52279a3082),(198,p 0x65931282e49cc24e52279a3082),(49,p 0x65931282a49cc24e52279a3082),(149,p 0x65931282a49cc24e52269a3082),(198,p 0x65931282a49cc24e51a6962882),(544,p 0xb52838a1082),(396,p 0xa52838a1082),(149,p 0x38a1082),(396,p 0xa1082)] ?_
  decide +kernel

theorem step4855 : Forces 13 101 7 [1,0,0,0,2,0,6,3,0,0,5,4] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step4856 : Forces 13 101 7 [1,0,0,0,2,0,0,3,6,0,5,4] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step11623 : Forces 13 101 8 [1,0,0,0,2,0,0,3,0,6,5,4] [7] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step108565 : Forces 13 101 11 [1,7,0,0,2,0,0,3,0,6,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step108566 : Forces 13 101 11 [1,7,10,0,2,0,0,3,0,6,5,4] [] Required := by
  refine priced 10000 [(769,p 0xc98941344831468a41852082902),(1539,p 0x99294113c63142908)] ?_
  decide +kernel

theorem step108567 : Forces 13 101 11 [1,7,0,10,2,0,0,3,0,6,5,4] [] Required := by
  refine priced 11 [(1,p 0xc9894154c8314418834518828c2)] ?_
  decide +kernel

theorem step353514 : Forces 13 101 14 [1,7,0,0,2,10,0,3,0,6,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step406115 : Forces 13 101 15 [1,7,13,0,2,10,0,3,0,6,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step406116 : Forces 13 101 15 [1,7,13,14,2,10,0,3,0,6,5,4] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0990730839439c8),(1667,p 0x94a441ce)] ?_
  decide +kernel

theorem step444800 : Forces 13 101 17 [1,7,13,0,2,10,14,3,0,6,5,4] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step444801 : Forces 13 101 17 [1,7,13,16,2,10,14,3,0,6,5,4] [] Required := by
  refine collision 2 4 4 8 29 ?_
  decide +kernel

theorem step444802 : Forces 13 101 17 [1,7,13,0,2,10,14,3,16,6,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step433067 : Forces 13 101 16 [1,7,13,0,2,10,14,3,0,6,5,4] [] Required := by
  refine splitGap ?_ step444800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444802⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406117 : Forces 13 101 15 [1,7,13,0,2,10,14,3,0,6,5,4] [] Required := by
  refine advance 9 12 ?_ step433067
  decide +kernel

theorem step406118 : Forces 13 101 15 [1,7,13,0,2,10,0,3,14,6,5,4] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step353515 : Forces 13 101 14 [1,7,13,0,2,10,0,3,0,6,5,4] [] Required := by
  refine splitGap ?_ step406115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406116⟩, True.intro⟩, True.intro⟩, step406117⟩, True.intro⟩, step406118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353516 : Forces 13 101 14 [1,7,0,13,2,10,0,3,0,6,5,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353517 : Forces 13 101 14 [1,7,0,0,2,10,13,3,0,6,5,4] [] Required := by
  refine priced 11 [(1,p 0x192d2812938d2c318818c2),(3,p 0x25291618c6)] ?_
  decide +kernel

theorem step353518 : Forces 13 101 14 [1,7,0,0,2,10,0,3,13,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step263195 : Forces 13 101 13 [1,7,0,0,2,10,0,3,0,6,5,4] [] Required := by
  refine splitGap ?_ step353514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353515⟩, step353516⟩, True.intro⟩, True.intro⟩, step353517⟩, True.intro⟩, step353518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175121 : Forces 13 101 12 [1,7,0,0,2,10,0,3,0,6,5,4] [] Required := by
  refine advance 4 6 ?_ step263195
  decide +kernel

theorem step108568 : Forces 13 101 11 [1,7,0,0,2,10,0,3,0,6,5,4] [] Required := by
  refine advance 9 11 ?_ step175121
  decide +kernel

theorem step108569 : Forces 13 101 11 [1,7,0,0,2,0,10,3,0,6,5,4] [] Required := by
  refine priced 9997 [(105,p 0xc98940c49ca92629134518828c2),(842,p 0xc98940a49c890628d2c518828c2),(579,p 0xd18c51618c6),(790,p 0x34631418c6)] ?_
  decide +kernel

theorem step108570 : Forces 13 101 11 [1,7,0,0,2,0,0,3,10,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step56543 : Forces 13 101 10 [1,7,0,0,2,0,0,3,0,6,5,4] [] Required := by
  refine splitGap ?_ step108565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108566⟩, step108567⟩, True.intro⟩, step108568⟩, step108569⟩, True.intro⟩, step108570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25631 : Forces 13 101 9 [1,7,0,0,2,0,0,3,0,6,5,4] [] Required := by
  refine advance 10 12 ?_ step56543
  decide +kernel

theorem step11624 : Forces 13 101 8 [1,7,0,0,2,0,0,3,0,6,5,4] [] Required := by
  refine advance 0 2 ?_ step25631
  decide +kernel

theorem step11625 : Forces 13 101 8 [1,0,7,0,2,0,0,3,0,6,5,4] [] Required := by
  refine priced 10001 [(686,p 0x1931282a890628d1883162882),(98,p 0x1931282a890628d1883122082),(589,p 0x1525282288e628b14830e1882),(392,p 0x4a5244d18c50e1882)] ?_
  decide +kernel

theorem step11626 : Forces 13 101 8 [1,0,0,7,2,0,0,3,0,6,5,4] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11627 : Forces 13 101 8 [1,0,0,0,2,7,0,3,0,6,5,4] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step11628 : Forces 13 101 8 [1,0,0,0,2,0,7,3,0,6,5,4] [] Required := by
  refine priced 9998 [(714,p 0x19312818939324c5226962882),(715,p 0xd18c51638a1082),(1428,p 0xa1082)] ?_
  decide +kernel

theorem step11629 : Forces 13 101 8 [1,0,0,0,2,0,0,3,7,6,5,4] [] Required := by
  refine priced 18 [(1,p 0x4d320c51e5962882),(1,p 0x4d11cc51a4922082),(1,p 0x44f18c51638e1882)] ?_
  decide +kernel

theorem step4857 : Forces 13 101 7 [1,0,0,0,2,0,0,3,0,6,5,4] [] Required := by
  refine splitGap ?_ step11623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11624⟩, step11625⟩, step11626⟩, True.intro⟩, step11627⟩, step11628⟩, True.intro⟩, step11629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1766 : Forces 13 101 6 [1,0,0,0,2,0,0,3,0,0,5,4] [] Required := by
  refine splitGap ?_ step4850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4851⟩, step4852⟩, step4853⟩, True.intro⟩, step4854⟩, step4855⟩, True.intro⟩, step4856⟩, step4857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step521 : Forces 13 101 5 [1,0,0,0,2,0,0,3,0,0,0,4] [] Required := by
  refine splitGap ?_ step1758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1759⟩, step1760⟩, step1761⟩, True.intro⟩, step1762⟩, step1763⟩, True.intro⟩, step1764⟩, step1765⟩, step1766⟩, True.intro⟩
  decide +kernel

theorem step109 : Forces 13 101 4 [1,0,0,0,2,0,0,3,0,0,0,0] [] Required := by
  refine splitGap ?_ step512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step513⟩, step514⟩, step515⟩, True.intro⟩, step516⟩, step517⟩, True.intro⟩, step518⟩, step519⟩, step520⟩, step521⟩
  decide +kernel

end Pure13L101
