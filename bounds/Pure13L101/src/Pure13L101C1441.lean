import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8375 : Forces 13 101 7 [1,0,0,0,4,5,0,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc20e51e5962882),(1,p 0x1964c5249a641cc1ce51a4922082),(1,p 0x3262944d11ce61638e1882)] ?_
  decide +kernel

theorem step40281 : Forces 13 101 9 [1,6,0,0,4,5,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step40282 : Forces 13 101 9 [1,6,8,0,4,5,0,0,3,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x659314932a94730939478c41862083102),(357,p 0x6592d492678e73073942908),(179,p 0x65529491e39cc),(2143,p 0x5ad6)] ?_
  decide +kernel

theorem step40283 : Forces 13 101 9 [1,6,0,8,4,5,0,0,3,0,0,2] [] Required := by
  refine priced 10005 [(192,p 0x659314932a92730939439c83c618830c2),(193,p 0x659314932a92730839439c834618830c2),(384,p 0x659314932992730839439c82c518828c2),(193,p 0x65931492e992730839439c82c518828c2),(576,p 0x1954a52439ce)] ?_
  decide +kernel

theorem step40284 : Forces 13 101 9 [1,6,0,0,4,5,8,0,3,0,0,2] [] Required := by
  refine priced 9999 [(312,p 0x659314932620e2d061482933c718838c2),(313,p 0x659314932520e290612828f3c618830c2),(625,p 0x1954a52418c6),(625,p 0x64a52818c6),(1563,p 0x5ad6)] ?_
  decide +kernel

theorem step40285 : Forces 13 101 9 [1,6,0,0,4,5,0,8,3,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x659314918a41524e612728f34618830c2),(694,p 0x659314918a41524e612728d2c518828c2),(139,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step40286 : Forces 13 101 9 [1,6,0,0,4,5,0,0,3,8,0,2] [] Required := by
  refine priced 10002 [(588,p 0x64c5a862d265528e612728f34618830c2),(294,p 0x64c5a862d254f1ce60e728d24318818c2),(294,p 0x64c5a862d254f1ce60e728b1c318818c2),(295,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step223189 : Forces 13 101 12 [1,6,0,0,4,5,0,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step316667 : Forces 13 101 13 [1,6,11,0,4,5,0,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step316668 : Forces 13 101 13 [1,6,11,12,4,5,0,0,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step316669 : Forces 13 101 13 [1,6,11,0,4,5,12,0,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step386207 : Forces 13 101 14 [1,6,11,0,4,5,0,12,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386208 : Forces 13 101 14 [1,6,11,13,4,5,0,12,3,0,8,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step386209 : Forces 13 101 14 [1,6,11,0,4,5,13,12,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step423355 : Forces 13 101 15 [1,6,11,0,4,5,0,12,3,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step423356 : Forces 13 101 15 [1,6,11,14,4,5,0,12,3,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step423357 : Forces 13 101 15 [1,6,11,0,4,5,14,12,3,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step386210 : Forces 13 101 14 [1,6,11,0,4,5,0,12,3,13,8,2] [] Required := by
  refine splitGap ?_ step423355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423356⟩, True.intro⟩, True.intro⟩, step423357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316670 : Forces 13 101 13 [1,6,11,0,4,5,0,12,3,0,8,2] [] Required := by
  refine splitGap ?_ step386207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386208⟩, True.intro⟩, True.intro⟩, step386209⟩, True.intro⟩, True.intro⟩, step386210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386211 : Forces 13 101 14 [1,6,11,0,4,5,0,0,3,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step386212 : Forces 13 101 14 [1,6,11,13,4,5,0,0,3,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step386213 : Forces 13 101 14 [1,6,11,0,4,5,13,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step423358 : Forces 13 101 15 [1,6,11,0,4,5,0,13,3,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step423359 : Forces 13 101 15 [1,6,11,14,4,5,0,13,3,12,8,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step423360 : Forces 13 101 15 [1,6,11,0,4,5,14,13,3,12,8,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step386214 : Forces 13 101 14 [1,6,11,0,4,5,0,13,3,12,8,2] [] Required := by
  refine splitGap ?_ step423358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423359⟩, True.intro⟩, True.intro⟩, step423360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316671 : Forces 13 101 13 [1,6,11,0,4,5,0,0,3,12,8,2] [] Required := by
  refine splitGap ?_ step386211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386212⟩, True.intro⟩, True.intro⟩, step386213⟩, step386214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223190 : Forces 13 101 12 [1,6,11,0,4,5,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316668⟩, True.intro⟩, True.intro⟩, step316669⟩, step316670⟩, True.intro⟩, step316671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223191 : Forces 13 101 12 [1,6,0,11,4,5,0,0,3,0,8,2] [] Required := by
  refine priced 28 [(1,p 0x19314932a94730939441c83c618830c2),(1,p 0x19314932992730939439c834618830c2),(1,p 0xc98a49344739839ca1c318818c2)] ?_
  decide +kernel

theorem step316672 : Forces 13 101 13 [1,6,0,0,4,5,11,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386215 : Forces 13 101 14 [1,6,12,0,4,5,11,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386216 : Forces 13 101 14 [1,6,12,13,4,5,11,0,3,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step386217 : Forces 13 101 14 [1,6,12,0,4,5,11,13,3,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386218 : Forces 13 101 14 [1,6,12,0,4,5,11,0,3,13,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step316673 : Forces 13 101 13 [1,6,12,0,4,5,11,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step386215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386217⟩, True.intro⟩, step386218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316674 : Forces 13 101 13 [1,6,0,12,4,5,11,0,3,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step316675 : Forces 13 101 13 [1,6,0,0,4,5,11,12,3,0,8,2] [] Required := by
  refine priced 50 [(4,p 0x326292314814a38f34518828c2),(1,p 0x326292314814a38d24418820c2)] ?_
  decide +kernel

theorem step316676 : Forces 13 101 13 [1,6,0,0,4,5,11,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step223192 : Forces 13 101 12 [1,6,0,0,4,5,11,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316673⟩, step316674⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316675⟩, True.intro⟩, step316676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223193 : Forces 13 101 12 [1,6,0,0,4,5,0,11,3,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x19314918a41524e612728f34518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step223194 : Forces 13 101 12 [1,6,0,0,4,5,0,0,3,11,8,2] [] Required := by
  refine priced 3 [(1,p 0x54f1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step144733 : Forces 13 101 11 [1,6,0,0,4,5,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223190⟩, step223191⟩, True.intro⟩, True.intro⟩, step223192⟩, step223193⟩, True.intro⟩, step223194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83746 : Forces 13 101 10 [1,6,0,0,4,5,0,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144733
  decide +kernel

theorem step40287 : Forces 13 101 9 [1,6,0,0,4,5,0,0,3,0,8,2] [] Required := by
  refine advance 4 6 ?_ step83746
  decide +kernel

theorem step18168 : Forces 13 101 8 [1,6,0,0,4,5,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40282⟩, step40283⟩, True.intro⟩, True.intro⟩, step40284⟩, step40285⟩, True.intro⟩, step40286⟩, step40287⟩, True.intro⟩
  decide +kernel

theorem step8376 : Forces 13 101 7 [1,6,0,0,4,5,0,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step18168
  decide +kernel

theorem step18169 : Forces 13 101 8 [1,0,6,0,4,5,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step18170 : Forces 13 101 8 [1,7,6,0,4,5,0,0,3,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x659314932a92730939478e41862083102),(1429,p 0x65529492239ce)] ?_
  decide +kernel

theorem step18171 : Forces 13 101 8 [1,0,6,7,4,5,0,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939841ca1ce4162882),(1,p 0x1964c5249a641cc1ce5122082),(1,p 0x3262944d11ce60e1882)] ?_
  decide +kernel

theorem step18172 : Forces 13 101 8 [1,0,6,0,4,5,7,0,3,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314932520e250612828f1c83162882),(834,p 0x65529490e1882)] ?_
  decide +kernel

theorem step18173 : Forces 13 101 8 [1,0,6,0,4,5,0,7,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step18174 : Forces 13 101 8 [1,0,6,0,4,5,0,0,3,7,0,2] [] Required := by
  refine priced 250 [(13,p 0x64c5a862d265928e614728f1c831a3082),(2,p 0x64c5a862d254f1ce60e728d1483122082),(18,p 0x3262d431692678e730b10830e1882)] ?_
  decide +kernel

theorem step18175 : Forces 13 101 8 [1,0,6,0,4,5,0,0,3,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step8377 : Forces 13 101 7 [1,0,6,0,4,5,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18170⟩, True.intro⟩, step18171⟩, True.intro⟩, True.intro⟩, step18172⟩, step18173⟩, True.intro⟩, step18174⟩, step18175⟩, True.intro⟩
  decide +kernel

theorem step8378 : Forces 13 101 7 [1,0,0,6,4,5,0,0,3,0,0,2] [] Required := by
  refine priced 10005 [(139,p 0xcb2629265528e612728939079e3882),(417,p 0xcb2629265524e612728939069a3082),(364,p 0xcb2629254f1ce60e72873906922082),(764,p 0x32a94a4911ce70a1082),(226,p 0x32529421080a1082)] ?_
  decide +kernel

theorem step8379 : Forces 13 101 7 [1,0,0,0,4,5,6,0,3,0,0,2] [] Required := by
  refine priced 9998 [(588,p 0xcb2629264c41c520c29052279e3882),(98,p 0x1954a52438e1882),(785,p 0x1954a52438a1082),(98,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step8380 : Forces 13 101 7 [1,0,0,0,4,5,0,6,3,0,0,2] [] Required := by
  refine collision 4 6 7 9 9 ?_
  decide +kernel

theorem step8381 : Forces 13 101 7 [1,0,0,0,4,5,0,0,3,6,0,2] [] Required := by
  refine collision 4 6 8 10 9 ?_
  decide +kernel

theorem step18176 : Forces 13 101 8 [1,0,0,0,4,5,0,0,3,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step18177 : Forces 13 101 8 [1,7,0,0,4,5,0,0,3,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step144734 : Forces 13 101 11 [1,0,7,0,4,5,0,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step316677 : Forces 13 101 13 [1,10,7,0,4,5,0,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step316678 : Forces 13 101 13 [1,10,7,12,4,5,0,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step316679 : Forces 13 101 13 [1,10,7,0,4,5,12,0,3,0,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step316680 : Forces 13 101 13 [1,10,7,0,4,5,0,12,3,0,6,2] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939468c41852082902),(1,p 0xc98a48c520992730939468c41852082902),(1,p 0xc98a48c520992730939468c41842082102)] ?_
  decide +kernel

theorem step316681 : Forces 13 101 13 [1,10,7,0,4,5,0,0,3,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step223195 : Forces 13 101 12 [1,10,7,0,4,5,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316678⟩, True.intro⟩, True.intro⟩, step316679⟩, step316680⟩, True.intro⟩, step316681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144735 : Forces 13 101 11 [1,10,7,0,4,5,0,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step223195
  decide +kernel

theorem step144736 : Forces 13 101 11 [1,0,7,10,4,5,0,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step144737 : Forces 13 101 11 [1,0,7,0,4,5,10,0,3,0,6,2] [] Required := by
  refine priced 10000 [(435,p 0x193149325a0e290612828f1c831a3082),(217,p 0x19314932520e250612828f1c831a3082),(435,p 0x19314926420e14840e1882)] ?_
  decide +kernel

theorem step144738 : Forces 13 101 11 [1,0,7,0,4,5,0,10,3,0,6,2] [] Required := by
  refine priced 10003 [(46,p 0x19314918a41930e618729320831a3082),(91,p 0x19314918a41524e612729320831a3082),(46,p 0x19314918a41524e612729120831a3082),(867,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step144739 : Forces 13 101 11 [1,0,7,0,4,5,0,0,3,10,6,2] [] Required := by
  refine priced 10006 [(556,p 0x65524e612728f1c831a3082),(1111,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step83747 : Forces 13 101 10 [1,0,7,0,4,5,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144735⟩, True.intro⟩, step144736⟩, True.intro⟩, True.intro⟩, step144737⟩, step144738⟩, True.intro⟩, step144739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40288 : Forces 13 101 9 [1,0,7,0,4,5,0,0,3,0,6,2] [] Required := by
  refine advance 4 6 ?_ step83747
  decide +kernel

theorem step18178 : Forces 13 101 8 [1,0,7,0,4,5,0,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40288
  decide +kernel

theorem step18179 : Forces 13 101 8 [1,0,0,7,4,5,0,0,3,0,6,2] [] Required := by
  refine priced 9999 [(616,p 0x32629265524e612728839079a3082),(142,p 0x32629265320e610728739069a3082),(285,p 0x1929492278e730739438a1082),(142,p 0x32529221080a1082),(284,p 0x629421080a1082)] ?_
  decide +kernel

theorem step18180 : Forces 13 101 8 [1,0,0,0,4,5,7,0,3,0,6,2] [] Required := by
  refine priced 9998 [(333,p 0x32629264c41c620c31052679e3882),(667,p 0xc98a49325071e58e1882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step18181 : Forces 13 101 8 [1,0,0,0,4,5,0,7,3,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x32629231482649cc20e51a6922082),(555,p 0x32629231482649cc20e51a5922082),(1111,p 0x1ce71238a1082),(556,p 0x1238a1082)] ?_
  decide +kernel

theorem step18182 : Forces 13 101 8 [1,0,0,0,4,5,0,0,3,7,6,2] [] Required := by
  refine priced 9998 [(105,p 0xcaa49cc20e51e6962882),(489,p 0xca649cc20e51e5962882),(105,p 0xca639cc1ce51e5962882),(175,p 0x9a239cc1ce51a58e1882),(839,p 0x4d11ce61638e1882),(175,p 0x44f1ce61638a1082)] ?_
  decide +kernel

theorem step8382 : Forces 13 101 7 [1,0,0,0,4,5,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step18176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18177⟩, step18178⟩, step18179⟩, True.intro⟩, True.intro⟩, step18180⟩, step18181⟩, True.intro⟩, step18182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3212 : Forces 13 101 6 [1,0,0,0,4,5,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step8375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8376⟩, step8377⟩, step8378⟩, True.intro⟩, True.intro⟩, step8379⟩, step8380⟩, True.intro⟩, step8381⟩, step8382⟩, True.intro⟩
  decide +kernel

end Pure13L101
