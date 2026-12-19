import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31336 : Forces 13 101 9 [1,0,6,0,7,0,0,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step121710 : Forces 13 101 11 [1,8,6,0,7,0,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step121711 : Forces 13 101 11 [1,8,6,10,7,0,0,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step194284 : Forces 13 101 12 [1,8,6,0,7,10,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step194285 : Forces 13 101 12 [1,8,6,11,7,10,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step194286 : Forces 13 101 12 [1,8,6,0,7,10,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step194287 : Forces 13 101 12 [1,8,6,0,7,10,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step194288 : Forces 13 101 12 [1,8,6,0,7,10,0,4,0,11,2,3] [] Required := by
  refine priced 10000 [(476,p 0x64c4a0990730839468c41852082902),(953,p 0x264a5020e7162106),(1428,p 0x992940839c2108),(953,p 0x12948839c2108)] ?_
  decide +kernel

theorem step121712 : Forces 13 101 11 [1,8,6,0,7,10,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194285⟩, True.intro⟩, True.intro⟩, step194286⟩, True.intro⟩, step194287⟩, step194288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121713 : Forces 13 101 11 [1,8,6,0,7,0,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step121714 : Forces 13 101 11 [1,8,6,0,7,0,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step121715 : Forces 13 101 11 [1,8,6,0,7,0,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66410 : Forces 13 101 10 [1,8,6,0,7,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121711⟩, True.intro⟩, step121712⟩, step121713⟩, True.intro⟩, step121714⟩, step121715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31337 : Forces 13 101 9 [1,8,6,0,7,0,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66410
  decide +kernel

theorem step31338 : Forces 13 101 9 [1,0,6,8,7,0,0,4,0,0,2,3] [] Required := by
  refine priced 10002 [(175,p 0x32c989413448314398818c3162882),(878,p 0x32c989413448314318818c3162882),(175,p 0x329929413448314318818c3162882)] ?_
  decide +kernel

theorem step66411 : Forces 13 101 10 [1,0,6,0,7,8,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step66412 : Forces 13 101 10 [1,9,6,0,7,8,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step66413 : Forces 13 101 10 [1,0,6,9,7,8,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step121716 : Forces 13 101 11 [1,0,6,0,7,8,9,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step121717 : Forces 13 101 11 [1,10,6,0,7,8,9,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step121718 : Forces 13 101 11 [1,0,6,10,7,8,9,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step121719 : Forces 13 101 11 [1,0,6,0,7,8,9,4,10,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step121720 : Forces 13 101 11 [1,0,6,0,7,8,9,4,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66414 : Forces 13 101 10 [1,0,6,0,7,8,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121717⟩, True.intro⟩, step121718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121719⟩, step121720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66415 : Forces 13 101 10 [1,0,6,0,7,8,0,4,9,0,2,3] [] Required := by
  refine priced 9998 [(357,p 0x19314918a41524e612728d1883162882),(357,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e612728d1883122082),(1072,p 0xa1082)] ?_
  decide +kernel

theorem step121721 : Forces 13 101 11 [1,0,6,0,7,8,0,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step121722 : Forces 13 101 11 [1,10,6,0,7,8,0,4,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step121723 : Forces 13 101 11 [1,0,6,10,7,8,0,4,0,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step121724 : Forces 13 101 11 [1,0,6,0,7,8,10,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step121725 : Forces 13 101 11 [1,0,6,0,7,8,0,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66416 : Forces 13 101 10 [1,0,6,0,7,8,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step121721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121722⟩, True.intro⟩, step121723⟩, True.intro⟩, True.intro⟩, step121724⟩, True.intro⟩, step121725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31339 : Forces 13 101 9 [1,0,6,0,7,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66412⟩, True.intro⟩, step66413⟩, True.intro⟩, True.intro⟩, step66414⟩, True.intro⟩, step66415⟩, step66416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66417 : Forces 13 101 10 [1,0,6,0,7,0,8,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step194289 : Forces 13 101 12 [1,9,6,0,7,0,8,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step365663 : Forces 13 101 14 [1,9,6,11,7,0,8,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365664 : Forces 13 101 14 [1,9,6,11,7,13,8,4,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step365665 : Forces 13 101 14 [1,9,6,11,7,0,8,4,13,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step365666 : Forces 13 101 14 [1,9,6,11,7,0,8,4,0,13,2,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step283024 : Forces 13 101 13 [1,9,6,11,7,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365664⟩, True.intro⟩, True.intro⟩, step365665⟩, step365666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194290 : Forces 13 101 12 [1,9,6,11,7,0,8,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step283024
  decide +kernel

theorem step365667 : Forces 13 101 14 [1,9,6,0,7,11,8,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step365668 : Forces 13 101 14 [1,9,6,13,7,11,8,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step412502 : Forces 13 101 15 [1,9,6,0,7,11,8,4,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412503 : Forces 13 101 15 [1,9,6,14,7,11,8,4,13,0,2,3] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step412504 : Forces 13 101 15 [1,9,6,0,7,11,8,4,13,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step365669 : Forces 13 101 14 [1,9,6,0,7,11,8,4,13,0,2,3] [] Required := by
  refine splitGap ?_ step412502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365670 : Forces 13 101 14 [1,9,6,0,7,11,8,4,0,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step283025 : Forces 13 101 13 [1,9,6,0,7,11,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365669⟩, step365670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194291 : Forces 13 101 12 [1,9,6,0,7,11,8,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step283025
  decide +kernel

theorem step194292 : Forces 13 101 12 [1,9,6,0,7,0,8,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step194293 : Forces 13 101 12 [1,9,6,0,7,0,8,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121726 : Forces 13 101 11 [1,9,6,0,7,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194290⟩, True.intro⟩, step194291⟩, True.intro⟩, True.intro⟩, step194292⟩, step194293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66418 : Forces 13 101 10 [1,9,6,0,7,0,8,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121726
  decide +kernel

theorem step66419 : Forces 13 101 10 [1,0,6,9,7,0,8,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a04a4e448314398818c3162882)] ?_
  decide +kernel

theorem step66420 : Forces 13 101 10 [1,0,6,0,7,9,8,4,0,0,2,3] [] Required := by
  refine priced 10005 [(192,p 0x1964c4a0624e312612929120831a3082),(193,p 0x1964c4a0624e292612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step66421 : Forces 13 101 10 [1,0,6,0,7,0,8,4,9,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step121727 : Forces 13 101 11 [1,0,6,0,7,0,8,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step121728 : Forces 13 101 11 [1,10,6,0,7,0,8,4,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step121729 : Forces 13 101 11 [1,0,6,10,7,0,8,4,0,9,2,3] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c8314398818c3162882),(715,p 0x4a521cc60a1082),(1428,p 0x18c60a1082)] ?_
  decide +kernel

theorem step121730 : Forces 13 101 11 [1,0,6,0,7,10,8,4,0,9,2,3] [] Required := by
  refine priced 10000 [(357,p 0x64c4a0624e25261292911c83162882),(1429,p 0xa92940b10830e1882),(357,p 0x992940b10830e1882)] ?_
  decide +kernel

theorem step121731 : Forces 13 101 11 [1,0,6,0,7,0,8,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66422 : Forces 13 101 10 [1,0,6,0,7,0,8,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step121727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121728⟩, True.intro⟩, step121729⟩, True.intro⟩, step121730⟩, True.intro⟩, True.intro⟩, step121731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31340 : Forces 13 101 9 [1,0,6,0,7,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66418⟩, True.intro⟩, step66419⟩, True.intro⟩, step66420⟩, True.intro⟩, True.intro⟩, step66421⟩, step66422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31341 : Forces 13 101 9 [1,0,6,0,7,0,0,4,8,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step66423 : Forces 13 101 10 [1,0,6,0,7,0,0,4,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step66424 : Forces 13 101 10 [1,9,6,0,7,0,0,4,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step66425 : Forces 13 101 10 [1,0,6,9,7,0,0,4,0,8,2,3] [] Required := by
  refine priced 20 [(2,p 0xc989413448314318818c3162882),(1,p 0x264a5044f18c50e1882),(1,p 0x318c)] ?_
  decide +kernel

theorem step194294 : Forces 13 101 12 [1,0,6,0,7,9,0,4,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step412505 : Forces 13 101 15 [1,11,6,0,7,9,0,4,0,8,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step412506 : Forces 13 101 15 [1,11,6,14,7,9,0,4,0,8,2,3] [] Required := by
  refine priced 10000 [(769,p 0x3262504c839841ca),(1539,p 0x1325282239cc)] ?_
  decide +kernel

theorem step412507 : Forces 13 101 15 [1,11,6,0,7,9,14,4,0,8,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step412508 : Forces 13 101 15 [1,11,6,0,7,9,0,4,14,8,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step365671 : Forces 13 101 14 [1,11,6,0,7,9,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step412505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412506⟩, True.intro⟩, True.intro⟩, step412507⟩, True.intro⟩, step412508⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283026 : Forces 13 101 13 [1,11,6,0,7,9,0,4,0,8,2,3] [] Required := by
  refine advance 9 12 ?_ step365671
  decide +kernel

theorem step194295 : Forces 13 101 12 [1,11,6,0,7,9,0,4,0,8,2,3] [] Required := by
  refine advance 0 2 ?_ step283026
  decide +kernel

theorem step194296 : Forces 13 101 12 [1,0,6,11,7,9,0,4,0,8,2,3] [] Required := by
  refine priced 10000 [(833,p 0x3262504c939841ca1ce4162882),(834,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step283027 : Forces 13 101 13 [1,0,6,0,7,9,11,4,0,8,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step283028 : Forces 13 101 13 [1,12,6,0,7,9,11,4,0,8,2,3] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step283029 : Forces 13 101 13 [1,0,6,12,7,9,11,4,0,8,2,3] [] Required := by
  refine priced 10000 [(833,p 0x3262502d27162882),(834,p 0x25290e1882)] ?_
  decide +kernel

theorem step283030 : Forces 13 101 13 [1,0,6,0,7,9,11,4,12,8,2,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step194297 : Forces 13 101 12 [1,0,6,0,7,9,11,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step283027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step283028⟩, True.intro⟩, step283029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194298 : Forces 13 101 12 [1,0,6,0,7,9,0,4,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step121732 : Forces 13 101 11 [1,0,6,0,7,9,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step194294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step194295⟩, True.intro⟩, step194296⟩, True.intro⟩, True.intro⟩, step194297⟩, True.intro⟩, step194298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66426 : Forces 13 101 10 [1,0,6,0,7,9,0,4,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step121732
  decide +kernel

theorem step66427 : Forces 13 101 10 [1,0,6,0,7,0,9,4,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step66428 : Forces 13 101 10 [1,0,6,0,7,0,0,4,9,8,2,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step31342 : Forces 13 101 9 [1,0,6,0,7,0,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step66423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66424⟩, True.intro⟩, step66425⟩, True.intro⟩, step66426⟩, step66427⟩, True.intro⟩, step66428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14221 : Forces 13 101 8 [1,0,6,0,7,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31337⟩, True.intro⟩, step31338⟩, True.intro⟩, step31339⟩, step31340⟩, True.intro⟩, step31341⟩, step31342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31343 : Forces 13 101 9 [1,0,6,0,0,7,0,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step121733 : Forces 13 101 11 [1,8,6,0,0,7,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step194299 : Forces 13 101 12 [1,8,6,10,0,7,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194300 : Forces 13 101 12 [1,8,6,10,11,7,0,4,0,0,2,3] [] Required := by
  refine priced 10001 [(335,p 0x1964c4a0992730839441c8),(439,p 0xcb262504c939841ca),(105,p 0xcb2625044839841ca),(167,p 0x65525282241cc),(460,p 0x65325282241cc),(42,p 0x5294)] ?_
  decide +kernel

theorem step194301 : Forces 13 101 12 [1,8,6,10,0,7,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step194302 : Forces 13 101 12 [1,8,6,10,0,7,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step194303 : Forces 13 101 12 [1,8,6,10,0,7,0,4,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step121734 : Forces 13 101 11 [1,8,6,10,0,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194300⟩, True.intro⟩, step194301⟩, True.intro⟩, step194302⟩, step194303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194304 : Forces 13 101 12 [1,8,6,0,10,7,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step194305 : Forces 13 101 12 [1,8,6,11,10,7,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step194306 : Forces 13 101 12 [1,8,6,0,10,7,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step194307 : Forces 13 101 12 [1,8,6,0,10,7,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step194308 : Forces 13 101 12 [1,8,6,0,10,7,0,4,0,11,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x264a5020e7122106),(3334,p 0x12948739c2108)] ?_
  decide +kernel

theorem step121735 : Forces 13 101 11 [1,8,6,0,10,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194305⟩, True.intro⟩, True.intro⟩, step194306⟩, True.intro⟩, step194307⟩, step194308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121736 : Forces 13 101 11 [1,8,6,0,0,7,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step121737 : Forces 13 101 11 [1,8,6,0,0,7,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step121738 : Forces 13 101 11 [1,8,6,0,0,7,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step66429 : Forces 13 101 10 [1,8,6,0,0,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121734⟩, step121735⟩, True.intro⟩, step121736⟩, True.intro⟩, step121737⟩, step121738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31344 : Forces 13 101 9 [1,8,6,0,0,7,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66429
  decide +kernel

theorem step66430 : Forces 13 101 10 [1,0,6,8,0,7,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step194309 : Forces 13 101 12 [1,9,6,8,0,7,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194310 : Forces 13 101 12 [1,9,6,8,11,7,0,4,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step194311 : Forces 13 101 12 [1,9,6,8,0,7,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step194312 : Forces 13 101 12 [1,9,6,8,0,7,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step194313 : Forces 13 101 12 [1,9,6,8,0,7,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121739 : Forces 13 101 11 [1,9,6,8,0,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194310⟩, True.intro⟩, step194311⟩, True.intro⟩, step194312⟩, step194313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66431 : Forces 13 101 10 [1,9,6,8,0,7,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121739
  decide +kernel

theorem step66432 : Forces 13 101 10 [1,0,6,8,9,7,0,4,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step121740 : Forces 13 101 11 [1,0,6,8,0,7,9,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step121741 : Forces 13 101 11 [1,10,6,8,0,7,9,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step121742 : Forces 13 101 11 [1,0,6,8,10,7,9,4,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step121743 : Forces 13 101 11 [1,0,6,8,0,7,9,4,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step121744 : Forces 13 101 11 [1,0,6,8,0,7,9,4,0,10,2,3] [] Required := by
  refine priced 5001 [(341,p 0x64c4a0624e25262241481ca3162882),(568,p 0x4a5214a50e1882)] ?_
  decide +kernel

theorem step66433 : Forces 13 101 10 [1,0,6,8,0,7,9,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121741⟩, True.intro⟩, True.intro⟩, step121742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121743⟩, step121744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121745 : Forces 13 101 11 [1,0,6,8,0,7,0,4,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step283031 : Forces 13 101 13 [1,10,6,8,0,7,0,4,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283032 : Forces 13 101 13 [1,10,6,8,12,7,0,4,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step283033 : Forces 13 101 13 [1,10,6,8,0,7,12,4,9,0,2,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step283034 : Forces 13 101 13 [1,10,6,8,0,7,0,4,9,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194314 : Forces 13 101 12 [1,10,6,8,0,7,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step283031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283032⟩, True.intro⟩, step283033⟩, True.intro⟩, True.intro⟩, step283034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121746 : Forces 13 101 11 [1,10,6,8,0,7,0,4,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step194314
  decide +kernel

theorem step121747 : Forces 13 101 11 [1,0,6,8,10,7,0,4,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step121748 : Forces 13 101 11 [1,0,6,8,0,7,10,4,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step121749 : Forces 13 101 11 [1,0,6,8,0,7,0,4,9,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step66434 : Forces 13 101 10 [1,0,6,8,0,7,0,4,9,0,2,3] [] Required := by
  refine splitGap ?_ step121745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121746⟩, True.intro⟩, True.intro⟩, step121747⟩, True.intro⟩, step121748⟩, True.intro⟩, True.intro⟩, step121749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66435 : Forces 13 101 10 [1,0,6,8,0,7,0,4,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step31345 : Forces 13 101 9 [1,0,6,8,0,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66431⟩, True.intro⟩, True.intro⟩, step66432⟩, True.intro⟩, step66433⟩, True.intro⟩, step66434⟩, step66435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66436 : Forces 13 101 10 [1,0,6,0,8,7,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step66437 : Forces 13 101 10 [1,9,6,0,8,7,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step66438 : Forces 13 101 10 [1,0,6,9,8,7,0,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step66439 : Forces 13 101 10 [1,0,6,0,8,7,9,4,0,0,2,3] [] Required := by
  refine priced 10005 [(192,p 0x1964c4a0624e312612929120831a3082),(193,p 0x1964c4a0624e292612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step66440 : Forces 13 101 10 [1,0,6,0,8,7,0,4,9,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step121750 : Forces 13 101 11 [1,0,6,0,8,7,0,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step121751 : Forces 13 101 11 [1,10,6,0,8,7,0,4,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step121752 : Forces 13 101 11 [1,0,6,10,8,7,0,4,0,9,2,3] [] Required := by
  refine priced 10000 [(978,p 0x3262504c839841ca1ce4162882),(109,p 0xc9894111ce6162882),(326,p 0x4a5220e70e1882)] ?_
  decide +kernel

theorem step121753 : Forces 13 101 11 [1,0,6,0,8,7,10,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step121754 : Forces 13 101 11 [1,0,6,0,8,7,0,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66441 : Forces 13 101 10 [1,0,6,0,8,7,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step121750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121751⟩, True.intro⟩, step121752⟩, True.intro⟩, True.intro⟩, step121753⟩, True.intro⟩, step121754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31346 : Forces 13 101 9 [1,0,6,0,8,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66437⟩, True.intro⟩, step66438⟩, True.intro⟩, True.intro⟩, step66439⟩, True.intro⟩, step66440⟩, step66441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66442 : Forces 13 101 10 [1,0,6,0,0,7,8,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step66443 : Forces 13 101 10 [1,9,6,0,0,7,8,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step66444 : Forces 13 101 10 [1,0,6,9,0,7,8,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step66445 : Forces 13 101 10 [1,0,6,0,9,7,8,4,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step66446 : Forces 13 101 10 [1,0,6,0,0,7,8,4,9,0,2,3] [] Required := by
  refine priced 10004 [(455,p 0x19314918a40c51c528c4d11c83162882),(454,p 0x325a923cb1083122082),(909,p 0x5a9434910830e1882)] ?_
  decide +kernel

theorem step66447 : Forces 13 101 10 [1,0,6,0,0,7,8,4,0,9,2,3] [] Required := by
  refine priced 10000 [(714,p 0xc98940b49c4a4c44f1c83122082),(1429,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step31347 : Forces 13 101 9 [1,0,6,0,0,7,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66443⟩, True.intro⟩, step66444⟩, step66445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66446⟩, step66447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66448 : Forces 13 101 10 [1,0,6,0,0,7,0,4,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step194315 : Forces 13 101 12 [1,9,6,0,0,7,0,4,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step365672 : Forces 13 101 14 [1,9,6,11,0,7,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step365673 : Forces 13 101 14 [1,9,6,11,13,7,0,4,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step365674 : Forces 13 101 14 [1,9,6,11,0,7,13,4,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step365675 : Forces 13 101 14 [1,9,6,11,0,7,0,4,8,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step283035 : Forces 13 101 13 [1,9,6,11,0,7,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365673⟩, True.intro⟩, step365674⟩, True.intro⟩, True.intro⟩, step365675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194316 : Forces 13 101 12 [1,9,6,11,0,7,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step283035
  decide +kernel

theorem step365676 : Forces 13 101 14 [1,9,6,0,11,7,0,4,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step365677 : Forces 13 101 14 [1,9,6,13,11,7,0,4,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step412509 : Forces 13 101 15 [1,9,6,0,11,7,13,4,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412510 : Forces 13 101 15 [1,9,6,14,11,7,13,4,8,0,2,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step412511 : Forces 13 101 15 [1,9,6,0,11,7,13,4,8,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step365678 : Forces 13 101 14 [1,9,6,0,11,7,13,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step412509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365679 : Forces 13 101 14 [1,9,6,0,11,7,0,4,8,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step283036 : Forces 13 101 13 [1,9,6,0,11,7,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step365676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365677⟩, True.intro⟩, True.intro⟩, step365678⟩, True.intro⟩, True.intro⟩, step365679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194317 : Forces 13 101 12 [1,9,6,0,11,7,0,4,8,0,2,3] [] Required := by
  refine advance 7 9 ?_ step283036
  decide +kernel

theorem step194318 : Forces 13 101 12 [1,9,6,0,0,7,11,4,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step194319 : Forces 13 101 12 [1,9,6,0,0,7,0,4,8,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121755 : Forces 13 101 11 [1,9,6,0,0,7,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step194315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194316⟩, step194317⟩, True.intro⟩, step194318⟩, True.intro⟩, True.intro⟩, step194319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66449 : Forces 13 101 10 [1,9,6,0,0,7,0,4,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121755
  decide +kernel

theorem step66450 : Forces 13 101 10 [1,0,6,9,0,7,0,4,8,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41324e622314818a3162882),(555,p 0x19314918a41324e622314818a3122082),(1111,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step66451 : Forces 13 101 10 [1,0,6,0,9,7,0,4,8,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step66452 : Forces 13 101 10 [1,0,6,0,0,7,9,4,8,0,2,3] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c4d120831a3082),(1022,p 0x629434910830e1882),(114,p 0x529434910830e1882),(454,p 0x10840a1082)] ?_
  decide +kernel

theorem step66453 : Forces 13 101 10 [1,0,6,0,0,7,0,4,8,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step31348 : Forces 13 101 9 [1,0,6,0,0,7,0,4,8,0,2,3] [] Required := by
  refine splitGap ?_ step66448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66449⟩, True.intro⟩, step66450⟩, step66451⟩, True.intro⟩, step66452⟩, True.intro⟩, True.intro⟩, step66453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66454 : Forces 13 101 10 [1,0,6,0,0,7,0,4,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step66455 : Forces 13 101 10 [1,9,6,0,0,7,0,4,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step194320 : Forces 13 101 12 [1,0,6,9,0,7,0,4,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step194321 : Forces 13 101 12 [1,11,6,9,0,7,0,4,0,8,2,3] [] Required := by
  refine priced 8 [(1,p 0x192d282241cc3c62902946),(1,p 0x4a52447398314a)] ?_
  decide +kernel

theorem step194322 : Forces 13 101 12 [1,0,6,9,11,7,0,4,0,8,2,3] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x12949120e60e1882)] ?_
  decide +kernel

theorem step194323 : Forces 13 101 12 [1,0,6,9,0,7,11,4,0,8,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step194324 : Forces 13 101 12 [1,0,6,9,0,7,0,4,11,8,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step121756 : Forces 13 101 11 [1,0,6,9,0,7,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step194320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step194321⟩, True.intro⟩, True.intro⟩, step194322⟩, True.intro⟩, step194323⟩, True.intro⟩, step194324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66456 : Forces 13 101 10 [1,0,6,9,0,7,0,4,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step121756
  decide +kernel

theorem step194325 : Forces 13 101 12 [1,0,6,0,9,7,0,4,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step412512 : Forces 13 101 15 [1,11,6,0,9,7,0,4,0,8,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step435957 : Forces 13 101 16 [1,11,6,14,9,7,0,4,0,8,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435958 : Forces 13 101 16 [1,11,6,14,9,7,15,4,0,8,2,3] [] Required := by
  refine collision 1 4 4 7 31 ?_
  decide +kernel

theorem step435959 : Forces 13 101 16 [1,11,6,14,9,7,0,4,15,8,2,3] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step412513 : Forces 13 101 15 [1,11,6,14,9,7,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step435957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435958⟩, True.intro⟩, step435959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412514 : Forces 13 101 15 [1,11,6,0,9,7,14,4,0,8,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step412515 : Forces 13 101 15 [1,11,6,0,9,7,0,4,14,8,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step365680 : Forces 13 101 14 [1,11,6,0,9,7,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step412512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412513⟩, True.intro⟩, True.intro⟩, step412514⟩, True.intro⟩, step412515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283037 : Forces 13 101 13 [1,11,6,0,9,7,0,4,0,8,2,3] [] Required := by
  refine advance 9 12 ?_ step365680
  decide +kernel

theorem step194326 : Forces 13 101 12 [1,11,6,0,9,7,0,4,0,8,2,3] [] Required := by
  refine advance 0 2 ?_ step283037
  decide +kernel

theorem step194327 : Forces 13 101 12 [1,0,6,11,9,7,0,4,0,8,2,3] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x12949120e60e1882)] ?_
  decide +kernel

theorem step194328 : Forces 13 101 12 [1,0,6,0,9,7,11,4,0,8,2,3] [] Required := by
  refine priced 9998 [(833,p 0x19312812938d1883122082),(834,p 0x992940b10830e1882),(416,p 0x992940910830e1882)] ?_
  decide +kernel

theorem step194329 : Forces 13 101 12 [1,0,6,0,9,7,0,4,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step121757 : Forces 13 101 11 [1,0,6,0,9,7,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step194325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step194326⟩, True.intro⟩, step194327⟩, True.intro⟩, True.intro⟩, step194328⟩, True.intro⟩, step194329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66457 : Forces 13 101 10 [1,0,6,0,9,7,0,4,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step121757
  decide +kernel

theorem step66458 : Forces 13 101 10 [1,0,6,0,0,7,9,4,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step66459 : Forces 13 101 10 [1,0,6,0,0,7,0,4,9,8,2,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step31349 : Forces 13 101 9 [1,0,6,0,0,7,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step66454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66455⟩, True.intro⟩, step66456⟩, step66457⟩, True.intro⟩, step66458⟩, True.intro⟩, step66459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14222 : Forces 13 101 8 [1,0,6,0,0,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31344⟩, True.intro⟩, step31345⟩, step31346⟩, True.intro⟩, step31347⟩, True.intro⟩, step31348⟩, step31349⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
