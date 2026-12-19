import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8416 : Forces 13 101 7 [1,0,0,0,5,4,0,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc20e51e5962882),(1,p 0x1964c5249a641cc1ce51a4922082),(1,p 0x3262944d11ce61638e1882)] ?_
  decide +kernel

theorem step40388 : Forces 13 101 9 [1,6,0,0,5,4,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step40389 : Forces 13 101 9 [1,6,8,0,5,4,0,0,3,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x659314932a94730939478c41862083102),(357,p 0x6592d492678e73073942908),(179,p 0x65529491e39cc),(2143,p 0x5ad6)] ?_
  decide +kernel

theorem step40390 : Forces 13 101 9 [1,6,0,8,5,4,0,0,3,0,0,2] [] Required := by
  refine priced 9999 [(571,p 0x659314932a94730939439c834618830c2),(286,p 0x65931492a992730739439c82c418820c2),(286,p 0x32c98a4933c739839ca24318818c2)] ?_
  decide +kernel

theorem step40391 : Forces 13 101 9 [1,6,0,0,5,4,8,0,3,0,0,2] [] Required := by
  refine priced 9999 [(312,p 0x659314932620e2d061482933c718838c2),(313,p 0x659314932520e290612828f3c618830c2),(625,p 0x1954a52418c6),(625,p 0x64a52818c6),(1563,p 0x5ad6)] ?_
  decide +kernel

theorem step40392 : Forces 13 101 9 [1,6,0,0,5,4,0,8,3,0,0,2] [] Required := by
  refine priced 9999 [(278,p 0x659314918a41524e612728f34618830c2),(694,p 0x659314918a41524e612728d2c518828c2),(139,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step40393 : Forces 13 101 9 [1,6,0,0,5,4,0,0,3,8,0,2] [] Required := by
  refine priced 10002 [(588,p 0x64c5a862d265528e612728f34618830c2),(294,p 0x64c5a862d254f1ce60e728d24318818c2),(294,p 0x64c5a862d254f1ce60e728b1c318818c2),(295,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step223349 : Forces 13 101 12 [1,6,0,0,5,4,0,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step316828 : Forces 13 101 13 [1,6,11,0,5,4,0,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step316829 : Forces 13 101 13 [1,6,11,12,5,4,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step386334 : Forces 13 101 14 [1,6,11,0,5,4,12,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386335 : Forces 13 101 14 [1,6,11,13,5,4,12,0,3,0,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step386336 : Forces 13 101 14 [1,6,11,0,5,4,12,13,3,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386337 : Forces 13 101 14 [1,6,11,0,5,4,12,0,3,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step316830 : Forces 13 101 13 [1,6,11,0,5,4,12,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step386334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386336⟩, True.intro⟩, step386337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386338 : Forces 13 101 14 [1,6,11,0,5,4,0,12,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step386339 : Forces 13 101 14 [1,6,11,13,5,4,0,12,3,0,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step386340 : Forces 13 101 14 [1,6,11,0,5,4,13,12,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step423406 : Forces 13 101 15 [1,6,11,0,5,4,0,12,3,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step423407 : Forces 13 101 15 [1,6,11,14,5,4,0,12,3,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step423408 : Forces 13 101 15 [1,6,11,0,5,4,14,12,3,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step386341 : Forces 13 101 14 [1,6,11,0,5,4,0,12,3,13,8,2] [] Required := by
  refine splitGap ?_ step423406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423407⟩, True.intro⟩, True.intro⟩, step423408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316831 : Forces 13 101 13 [1,6,11,0,5,4,0,12,3,0,8,2] [] Required := by
  refine splitGap ?_ step386338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386339⟩, True.intro⟩, True.intro⟩, step386340⟩, True.intro⟩, True.intro⟩, step386341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386342 : Forces 13 101 14 [1,6,11,0,5,4,0,0,3,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step386343 : Forces 13 101 14 [1,6,11,13,5,4,0,0,3,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step386344 : Forces 13 101 14 [1,6,11,0,5,4,13,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step423409 : Forces 13 101 15 [1,6,11,0,5,4,0,13,3,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step423410 : Forces 13 101 15 [1,6,11,14,5,4,0,13,3,12,8,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step423411 : Forces 13 101 15 [1,6,11,0,5,4,14,13,3,12,8,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step386345 : Forces 13 101 14 [1,6,11,0,5,4,0,13,3,12,8,2] [] Required := by
  refine splitGap ?_ step423409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423410⟩, True.intro⟩, True.intro⟩, step423411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316832 : Forces 13 101 13 [1,6,11,0,5,4,0,0,3,12,8,2] [] Required := by
  refine splitGap ?_ step386342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386343⟩, True.intro⟩, True.intro⟩, step386344⟩, step386345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223350 : Forces 13 101 12 [1,6,11,0,5,4,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316829⟩, True.intro⟩, True.intro⟩, step316830⟩, step316831⟩, True.intro⟩, step316832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223351 : Forces 13 101 12 [1,6,0,11,5,4,0,0,3,0,8,2] [] Required := by
  refine priced 9999 [(833,p 0x19314932992730939439c834518828c2),(417,p 0xc98a4933c739839ca24318818c2)] ?_
  decide +kernel

theorem step316833 : Forces 13 101 13 [1,6,0,0,5,4,11,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386346 : Forces 13 101 14 [1,6,12,0,5,4,11,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386347 : Forces 13 101 14 [1,6,12,13,5,4,11,0,3,0,8,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step386348 : Forces 13 101 14 [1,6,12,0,5,4,11,13,3,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x326292314814a38a51878c41852082902)] ?_
  decide +kernel

theorem step423412 : Forces 13 101 15 [1,6,12,0,5,4,11,0,3,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step423413 : Forces 13 101 15 [1,6,12,14,5,4,11,0,3,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step423414 : Forces 13 101 15 [1,6,12,0,5,4,11,14,3,13,8,2] [] Required := by
  refine priced 4 [(1,p 0x2908),(2,p 0x2108)] ?_
  decide +kernel

theorem step386349 : Forces 13 101 14 [1,6,12,0,5,4,11,0,3,13,8,2] [] Required := by
  refine splitGap ?_ step423412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316834 : Forces 13 101 13 [1,6,12,0,5,4,11,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step386346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386348⟩, True.intro⟩, step386349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316835 : Forces 13 101 13 [1,6,0,12,5,4,11,0,3,0,8,2] [] Required := by
  refine priced 9997 [(96,p 0xc98a499310718830a4144a083c618830c2),(673,p 0x64c524c9483894184a0a3c618830c2)] ?_
  decide +kernel

theorem step316836 : Forces 13 101 13 [1,6,0,0,5,4,11,12,3,0,8,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step316837 : Forces 13 101 13 [1,6,0,0,5,4,11,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step223352 : Forces 13 101 12 [1,6,0,0,5,4,11,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316834⟩, step316835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316836⟩, True.intro⟩, step316837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223353 : Forces 13 101 12 [1,6,0,0,5,4,0,11,3,0,8,2] [] Required := by
  refine priced 10005 [(725,p 0x19314918a41528e612728f34618830c2),(145,p 0x19314918a41324e612728d24318818c2),(724,p 0xa52818c6)] ?_
  decide +kernel

theorem step223354 : Forces 13 101 12 [1,6,0,0,5,4,0,0,3,11,8,2] [] Required := by
  refine priced 3 [(1,p 0x54f1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step144846 : Forces 13 101 11 [1,6,0,0,5,4,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223350⟩, step223351⟩, True.intro⟩, True.intro⟩, step223352⟩, step223353⟩, True.intro⟩, step223354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83894 : Forces 13 101 10 [1,6,0,0,5,4,0,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144846
  decide +kernel

theorem step40394 : Forces 13 101 9 [1,6,0,0,5,4,0,0,3,0,8,2] [] Required := by
  refine advance 4 6 ?_ step83894
  decide +kernel

theorem step18231 : Forces 13 101 8 [1,6,0,0,5,4,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40389⟩, step40390⟩, True.intro⟩, True.intro⟩, step40391⟩, step40392⟩, True.intro⟩, step40393⟩, step40394⟩, True.intro⟩
  decide +kernel

theorem step8417 : Forces 13 101 7 [1,6,0,0,5,4,0,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step18231
  decide +kernel

theorem step18232 : Forces 13 101 8 [1,0,6,0,5,4,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step18233 : Forces 13 101 8 [1,7,6,0,5,4,0,0,3,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x659314932a92730939478e41862083102),(1429,p 0x65529492239ce)] ?_
  decide +kernel

theorem step18234 : Forces 13 101 8 [1,0,6,7,5,4,0,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939841ca1ce4162882),(1,p 0x1964c5249a641cc1ce5122082),(1,p 0x3262944d11ce60e1882)] ?_
  decide +kernel

theorem step18235 : Forces 13 101 8 [1,0,6,0,5,4,7,0,3,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314932520e250612828f1c83162882),(834,p 0x65529490e1882)] ?_
  decide +kernel

theorem step18236 : Forces 13 101 8 [1,0,6,0,5,4,0,7,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step18237 : Forces 13 101 8 [1,0,6,0,5,4,0,0,3,7,0,2] [] Required := by
  refine priced 250 [(13,p 0x64c5a862d265928e614728f1c831a3082),(2,p 0x64c5a862d254f1ce60e728d1483122082),(18,p 0x3262d431692678e730b10830e1882)] ?_
  decide +kernel

theorem step18238 : Forces 13 101 8 [1,0,6,0,5,4,0,0,3,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step8418 : Forces 13 101 7 [1,0,6,0,5,4,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18233⟩, True.intro⟩, step18234⟩, True.intro⟩, True.intro⟩, step18235⟩, step18236⟩, True.intro⟩, step18237⟩, step18238⟩, True.intro⟩
  decide +kernel

theorem step8419 : Forces 13 101 7 [1,0,0,6,5,4,0,0,3,0,0,2] [] Required := by
  refine priced 10005 [(139,p 0xcb2629265528e612728939079e3882),(417,p 0xcb2629265524e612728939069a3082),(364,p 0xcb2629254f1ce60e72873906922082),(764,p 0x32a94a4911ce70a1082),(226,p 0x32529421080a1082)] ?_
  decide +kernel

theorem step8420 : Forces 13 101 7 [1,0,0,0,5,4,6,0,3,0,0,2] [] Required := by
  refine priced 9998 [(588,p 0xcb2629264c41c520c29052279e3882),(98,p 0x1954a52438e1882),(785,p 0x1954a52438a1082),(98,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step8421 : Forces 13 101 7 [1,0,0,0,5,4,0,6,3,0,0,2] [] Required := by
  refine collision 4 6 7 9 9 ?_
  decide +kernel

theorem step8422 : Forces 13 101 7 [1,0,0,0,5,4,0,0,3,6,0,2] [] Required := by
  refine collision 4 6 8 10 9 ?_
  decide +kernel

theorem step18239 : Forces 13 101 8 [1,0,0,0,5,4,0,0,3,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc20e51e5962882),(1,p 0x64c5249a641cc1ce51a4922082),(1,p 0x62944d11ce61638e1882)] ?_
  decide +kernel

theorem step18240 : Forces 13 101 8 [1,7,0,0,5,4,0,0,3,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step144847 : Forces 13 101 11 [1,0,7,0,5,4,0,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step316838 : Forces 13 101 13 [1,10,7,0,5,4,0,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step316839 : Forces 13 101 13 [1,10,7,12,5,4,0,0,3,0,6,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step386350 : Forces 13 101 14 [1,10,7,0,5,4,12,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386351 : Forces 13 101 14 [1,10,7,13,5,4,12,0,3,0,6,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step386352 : Forces 13 101 14 [1,10,7,0,5,4,12,13,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386353 : Forces 13 101 14 [1,10,7,0,5,4,12,0,3,13,6,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step316840 : Forces 13 101 13 [1,10,7,0,5,4,12,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step386350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386352⟩, True.intro⟩, step386353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316841 : Forces 13 101 13 [1,10,7,0,5,4,0,12,3,0,6,2] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939468c41852082902),(1,p 0xc98a48c520992730939468c41852082902),(1,p 0xc98a48c520992730939468c41842082102)] ?_
  decide +kernel

theorem step316842 : Forces 13 101 13 [1,10,7,0,5,4,0,0,3,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step223355 : Forces 13 101 12 [1,10,7,0,5,4,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step316838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316839⟩, True.intro⟩, True.intro⟩, step316840⟩, step316841⟩, True.intro⟩, step316842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144848 : Forces 13 101 11 [1,10,7,0,5,4,0,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step223355
  decide +kernel

theorem step144849 : Forces 13 101 11 [1,0,7,10,5,4,0,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step144850 : Forces 13 101 11 [1,0,7,0,5,4,10,0,3,0,6,2] [] Required := by
  refine priced 10000 [(435,p 0x193149325a0e290612828f1c831a3082),(217,p 0x19314932520e250612828f1c831a3082),(435,p 0x19314926420e14840e1882)] ?_
  decide +kernel

theorem step144851 : Forces 13 101 11 [1,0,7,0,5,4,0,10,3,0,6,2] [] Required := by
  refine priced 10003 [(46,p 0x19314918a41930e618729320831a3082),(91,p 0x19314918a41524e612729320831a3082),(46,p 0x19314918a41524e612729120831a3082),(867,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step144852 : Forces 13 101 11 [1,0,7,0,5,4,0,0,3,10,6,2] [] Required := by
  refine priced 5000 [(156,p 0x65524e612728f18830e1882),(521,p 0x4d11ce60e728d14830e1882),(52,p 0x4cf1ce60e728d14830e1882),(521,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step83895 : Forces 13 101 10 [1,0,7,0,5,4,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144848⟩, True.intro⟩, step144849⟩, True.intro⟩, True.intro⟩, step144850⟩, step144851⟩, True.intro⟩, step144852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40395 : Forces 13 101 9 [1,0,7,0,5,4,0,0,3,0,6,2] [] Required := by
  refine advance 4 6 ?_ step83895
  decide +kernel

theorem step18241 : Forces 13 101 8 [1,0,7,0,5,4,0,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40395
  decide +kernel

theorem step18242 : Forces 13 101 8 [1,0,0,7,5,4,0,0,3,0,6,2] [] Required := by
  refine priced 9999 [(616,p 0x32629265524e612728839079a3082),(142,p 0x32629265320e610728739069a3082),(285,p 0x1929492278e730739438a1082),(142,p 0x32529221080a1082),(284,p 0x629421080a1082)] ?_
  decide +kernel

theorem step18243 : Forces 13 101 8 [1,0,0,0,5,4,7,0,3,0,6,2] [] Required := by
  refine priced 9998 [(333,p 0x32629264c41c620c31052679e3882),(667,p 0xc98a49325071e58e1882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step18244 : Forces 13 101 8 [1,0,0,0,5,4,0,7,3,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0x32629231482649cc20e51a6922082),(555,p 0x32629231482649cc20e51a5922082),(1111,p 0x1ce71238a1082),(556,p 0x1238a1082)] ?_
  decide +kernel

theorem step18245 : Forces 13 101 8 [1,0,0,0,5,4,0,0,3,7,6,2] [] Required := by
  refine priced 10000 [(357,p 0xcaa49cc20e51e6922082),(119,p 0x9a641cc1ce51a4922082),(238,p 0x9a239cc1ce51a48e1882),(1429,p 0x4d11ce61638e1882),(238,p 0x4cf1ce61638a1082)] ?_
  decide +kernel

theorem step8423 : Forces 13 101 7 [1,0,0,0,5,4,0,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step18239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18240⟩, step18241⟩, step18242⟩, True.intro⟩, True.intro⟩, step18243⟩, step18244⟩, True.intro⟩, step18245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3221 : Forces 13 101 6 [1,0,0,0,5,4,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step8416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8417⟩, step8418⟩, step8419⟩, True.intro⟩, True.intro⟩, step8420⟩, step8421⟩, True.intro⟩, step8422⟩, step8423⟩, True.intro⟩
  decide +kernel

theorem step8424 : Forces 13 101 7 [1,0,0,0,0,4,5,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92838941889e5962882),(1,p 0x1964c524992838841879a4922082),(1,p 0x3262944c841c69638e1882)] ?_
  decide +kernel

theorem step40396 : Forces 13 101 9 [1,6,0,0,0,4,5,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step144853 : Forces 13 101 11 [1,6,8,0,0,4,5,0,3,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step144854 : Forces 13 101 11 [1,6,8,10,0,4,5,0,3,0,0,2] [] Required := by
  refine priced 9996 [(222,p 0x32c98a499310718831324a41051872883942),(1111,p 0x6593149264a0e21061e3148)] ?_
  decide +kernel

theorem step144855 : Forces 13 101 11 [1,6,8,0,10,4,5,0,3,0,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step144856 : Forces 13 101 11 [1,6,8,0,0,4,5,10,3,0,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step144857 : Forces 13 101 11 [1,6,8,0,0,4,5,0,3,10,0,2] [] Required := by
  refine priced 80 [(1,p 0x3262d4316932620e31062a78e41872083902),(4,p 0x3262d431692a4a0e25061e68841842082102),(6,p 0x3262d43169264a0e21061e68841842082102),(4,p 0x62d621081e2108)] ?_
  decide +kernel

theorem step223356 : Forces 13 101 12 [1,6,8,0,0,4,5,0,3,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step223357 : Forces 13 101 12 [1,6,8,11,0,4,5,0,3,0,10,2] [] Required := by
  refine priced 10003 [(357,p 0xc98a495250712830f1ca40c51852882942),(1072,p 0x32629254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step223358 : Forces 13 101 12 [1,6,8,0,11,4,5,0,3,0,10,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step223359 : Forces 13 101 12 [1,6,8,0,0,4,5,11,3,0,10,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step223360 : Forces 13 101 12 [1,6,8,0,0,4,5,0,3,11,10,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144858 : Forces 13 101 11 [1,6,8,0,0,4,5,0,3,0,10,2] [] Required := by
  refine splitGap ?_ step223356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223357⟩, step223358⟩, True.intro⟩, True.intro⟩, step223359⟩, True.intro⟩, step223360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83896 : Forces 13 101 10 [1,6,8,0,0,4,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step144853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144854⟩, step144855⟩, True.intro⟩, True.intro⟩, step144856⟩, True.intro⟩, step144857⟩, step144858⟩, True.intro⟩
  decide +kernel

theorem step40397 : Forces 13 101 9 [1,6,8,0,0,4,5,0,3,0,0,2] [] Required := by
  refine advance 5 7 ?_ step83896
  decide +kernel

theorem step40398 : Forces 13 101 9 [1,6,0,8,0,4,5,0,3,0,0,2] [] Required := by
  refine priced 9999 [(115,p 0x65931492a4a0e25062649483c718838c2),(919,p 0x65931492a4a0e25061e394824418820c2),(460,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step40399 : Forces 13 101 9 [1,6,0,0,8,4,5,0,3,0,0,2] [] Required := by
  refine priced 9999 [(312,p 0x659314932620e2d061482933c718838c2),(313,p 0x659314932520e290612828f3c618830c2),(625,p 0x1954a52418c6),(625,p 0x64a52818c6),(1563,p 0x5ad6)] ?_
  decide +kernel

theorem step40400 : Forces 13 101 9 [1,6,0,0,0,4,5,8,3,0,0,2] [] Required := by
  refine priced 10002 [(417,p 0x659314918a40c51c5a8c4d334618830c2),(416,p 0x1964c52452903cd24418820c2),(625,p 0xcaa529234924318818c2)] ?_
  decide +kernel

theorem step40401 : Forces 13 101 9 [1,6,0,0,0,4,5,0,3,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a862d254a41c4a0c3cf2c418820c2),(1,p 0x64c5a862d254a41c420c3cf24418820c2),(1,p 0x64c5a842103c91c318818c2)] ?_
  decide +kernel

theorem step223361 : Forces 13 101 12 [1,6,0,0,0,4,5,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step223362 : Forces 13 101 12 [1,6,11,0,0,4,5,0,3,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e68841842082102)] ?_
  decide +kernel

theorem step223363 : Forces 13 101 12 [1,6,0,11,0,4,5,0,3,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step316843 : Forces 13 101 13 [1,6,0,0,11,4,5,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386354 : Forces 13 101 14 [1,6,12,0,11,4,5,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386355 : Forces 13 101 14 [1,6,12,13,11,4,5,0,3,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step386356 : Forces 13 101 14 [1,6,12,0,11,4,5,13,3,0,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step423415 : Forces 13 101 15 [1,6,12,0,11,4,5,0,3,13,8,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step423416 : Forces 13 101 15 [1,6,12,14,11,4,5,0,3,13,8,2] [] Required := by
  refine collision 2 4 8 12 26 ?_
  decide +kernel

theorem step423417 : Forces 13 101 15 [1,6,12,0,11,4,5,14,3,13,8,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step386357 : Forces 13 101 14 [1,6,12,0,11,4,5,0,3,13,8,2] [] Required := by
  refine splitGap ?_ step423415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316844 : Forces 13 101 13 [1,6,12,0,11,4,5,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step386354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386356⟩, True.intro⟩, step386357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316845 : Forces 13 101 13 [1,6,0,12,11,4,5,0,3,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step316846 : Forces 13 101 13 [1,6,0,0,11,4,5,12,3,0,8,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step316847 : Forces 13 101 13 [1,6,0,0,11,4,5,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step223364 : Forces 13 101 12 [1,6,0,0,11,4,5,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316844⟩, step316845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316846⟩, True.intro⟩, step316847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223365 : Forces 13 101 12 [1,6,0,0,0,4,5,11,3,0,8,2] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c5205a8e4cf2c418820c2),(588,p 0x3262923cd24418820c2),(1765,p 0x59218c6)] ?_
  decide +kernel

theorem step223366 : Forces 13 101 12 [1,6,0,0,0,4,5,0,3,11,8,2] [] Required := by
  refine priced 10003 [(1429,p 0x54941c4a0c3cf24418820c2),(1428,p 0x529418c6)] ?_
  decide +kernel

theorem step144859 : Forces 13 101 11 [1,6,0,0,0,4,5,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223362⟩, step223363⟩, step223364⟩, True.intro⟩, True.intro⟩, step223365⟩, True.intro⟩, step223366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83897 : Forces 13 101 10 [1,6,0,0,0,4,5,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144859
  decide +kernel

theorem step40402 : Forces 13 101 9 [1,6,0,0,0,4,5,0,3,0,8,2] [] Required := by
  refine advance 5 7 ?_ step83897
  decide +kernel

theorem step18246 : Forces 13 101 8 [1,6,0,0,0,4,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40397⟩, step40398⟩, step40399⟩, True.intro⟩, True.intro⟩, step40400⟩, True.intro⟩, step40401⟩, step40402⟩, True.intro⟩
  decide +kernel

theorem step8425 : Forces 13 101 7 [1,6,0,0,0,4,5,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step18246
  decide +kernel

theorem step18247 : Forces 13 101 8 [1,0,6,0,0,4,5,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step18248 : Forces 13 101 8 [1,7,6,0,0,4,5,0,3,0,0,2] [] Required := by
  refine priced 9999 [(85,p 0x659314932620e31062a88e41872083902),(169,p 0x659314932520e29062678e41862083102),(932,p 0x6593149264a0e25061e68841842082102),(594,p 0xcaa529221081a2108),(847,p 0x5ad6)] ?_
  decide +kernel

theorem step18249 : Forces 13 101 8 [1,0,6,7,0,4,5,0,3,0,0,2] [] Required := by
  refine priced 10002 [(566,p 0x65931492a4a0e25061e39481ca3122082),(94,p 0x32c98a493250712830f18a4122082),(868,p 0x32c98a493250710830f18a4122082),(95,p 0xcaa52924c941c420c14a5122082),(37,p 0x6552949264a0e21060a1082),(95,p 0x316b264a0e21060a1082)] ?_
  decide +kernel

theorem step18250 : Forces 13 101 8 [1,0,6,0,7,4,5,0,3,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314932520e250612828f1c83162882),(834,p 0x65529490e1882)] ?_
  decide +kernel

theorem step18251 : Forces 13 101 8 [1,0,6,0,0,4,5,7,3,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32c98a48c520528e44d1883162882),(222,p 0x1964c524629044d1883162882),(126,p 0x1964c5245a9044d1483162882),(159,p 0x1964b524529044b1483162882),(601,p 0x32629434910830e1882),(32,p 0x3262942c910830e1882),(31,p 0x32529414a50e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step18252 : Forces 13 101 8 [1,0,6,0,0,4,5,0,3,7,0,2] [] Required := by
  refine priced 10005 [(313,p 0x64c5a862d264c41c520c4cf1c831a3082),(250,p 0x64c5a862d254a41c4a0c3cd1483122082),(562,p 0x64c5a862d24c941c420c3cd1083122082),(250,p 0xc98b50c5a44a103c910830e1882),(250,p 0x62d614a50e1882)] ?_
  decide +kernel

theorem step18253 : Forces 13 101 8 [1,0,6,0,0,4,5,0,3,0,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step8426 : Forces 13 101 7 [1,0,6,0,0,4,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18248⟩, True.intro⟩, step18249⟩, step18250⟩, True.intro⟩, True.intro⟩, step18251⟩, True.intro⟩, step18252⟩, step18253⟩, True.intro⟩
  decide +kernel

theorem step8427 : Forces 13 101 7 [1,0,0,6,0,4,5,0,3,0,0,2] [] Required := by
  refine priced 9998 [(164,p 0xcb2629254941c4a0c44729079a3082),(984,p 0xcb2629254941c4a0c3c72904922082),(163,p 0xcb262924c941c4a0c3c72904922082),(164,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step8428 : Forces 13 101 7 [1,0,0,0,6,4,5,0,3,0,0,2] [] Required := by
  refine priced 9998 [(588,p 0xcb2629264c41c520c29052279e3882),(98,p 0x1954a52438e1882),(785,p 0x1954a52438a1082),(98,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step8429 : Forces 13 101 7 [1,0,0,0,0,4,5,6,3,0,0,2] [] Required := by
  refine collision 5 7 7 9 9 ?_
  decide +kernel

theorem step8430 : Forces 13 101 7 [1,0,0,0,0,4,5,0,3,6,0,2] [] Required := by
  refine collision 5 7 8 10 9 ?_
  decide +kernel

theorem step8431 : Forces 13 101 7 [1,0,0,0,0,4,5,0,3,0,6,2] [] Required := by
  refine priced 10002 [(556,p 0x64c524992838941879e5922082),(555,p 0x64c524992838941879a4922082),(556,p 0x64c524992838941879a48e1882),(555,p 0x529438a1082)] ?_
  decide +kernel

theorem step3222 : Forces 13 101 6 [1,0,0,0,0,4,5,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step8424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8425⟩, step8426⟩, step8427⟩, step8428⟩, True.intro⟩, True.intro⟩, step8429⟩, True.intro⟩, step8430⟩, step8431⟩, True.intro⟩
  decide +kernel

theorem step3223 : Forces 13 101 6 [1,0,0,0,0,4,0,5,3,0,0,2] [] Required := by
  refine priced 9998 [(194,p 0x1964c524629054939899e69a3082),(48,p 0x1964c524629054939899e6962882),(193,p 0x1964c524629054939899a6962882),(130,p 0x1964c524629054939899a5922082),(161,p 0x1964c52462904c939899a5922082),(322,p 0x1964c52462904c939889a5922082),(81,p 0x62d61ce71238e1882),(645,p 0x316b1238a1082),(81,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step3224 : Forces 13 101 6 [1,0,0,0,0,4,0,0,3,5,0,2] [] Required := by
  refine priced 10001 [(263,p 0x19316a18b49954a39899e69a3082),(461,p 0x19316a18b49554939879a4922082),(460,p 0x19316a18b49544739879a4922082),(132,p 0x19316a18b49544739879a48e1882),(131,p 0x19316a18b4933c739879a38e1882),(132,p 0x19316a18b4933c739879238e1882)] ?_
  decide +kernel

theorem step8432 : Forces 13 101 7 [1,0,0,0,0,4,0,0,3,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step8433 : Forces 13 101 7 [1,6,0,0,0,4,0,0,3,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

end Pure13L101
