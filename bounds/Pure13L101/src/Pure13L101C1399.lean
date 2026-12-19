import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39769 : Forces 13 101 9 [1,0,5,0,0,0,0,3,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step39770 : Forces 13 101 9 [1,8,5,0,0,0,0,3,0,7,4,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step39771 : Forces 13 101 9 [1,0,5,8,0,0,0,3,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step82872 : Forces 13 101 10 [1,0,5,0,8,0,0,3,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step82873 : Forces 13 101 10 [1,9,5,0,8,0,0,3,0,7,4,2] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step82874 : Forces 13 101 10 [1,0,5,9,8,0,0,3,0,7,4,2] [] Required := by
  refine priced 10000 [(1071,p 0xc989413448314318818c3162882),(358,p 0x4a5244d18c50e1882),(714,p 0x318c)] ?_
  decide +kernel

theorem step143620 : Forces 13 101 11 [1,0,5,0,8,9,0,3,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step143621 : Forces 13 101 11 [1,10,5,0,8,9,0,3,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143622 : Forces 13 101 11 [1,0,5,10,8,9,0,3,0,7,4,2] [] Required := by
  refine priced 10002 [(357,p 0x3262504c939841ca1ce4162882),(357,p 0x32625044839841ca1ce4162882),(715,p 0x1729282241cc20e5122082)] ?_
  decide +kernel

theorem step143623 : Forces 13 101 11 [1,0,5,0,8,9,10,3,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143624 : Forces 13 101 11 [1,0,5,0,8,9,0,3,10,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82875 : Forces 13 101 10 [1,0,5,0,8,9,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step143620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143621⟩, True.intro⟩, step143622⟩, True.intro⟩, True.intro⟩, step143623⟩, True.intro⟩, step143624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143625 : Forces 13 101 11 [1,0,5,0,8,0,9,3,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step143626 : Forces 13 101 11 [1,10,5,0,8,0,9,3,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143627 : Forces 13 101 11 [1,0,5,10,8,0,9,3,0,7,4,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0624e44831439881cc3162882),(2,p 0x992940f18c50e1882)] ?_
  decide +kernel

theorem step422620 : Forces 13 101 15 [1,0,5,0,8,10,9,3,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step422621 : Forces 13 101 15 [1,14,5,0,8,10,9,3,0,7,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step422622 : Forces 13 101 15 [1,0,5,14,8,10,9,3,0,7,4,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step422623 : Forces 13 101 15 [1,0,5,0,8,10,9,3,14,7,4,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step385066 : Forces 13 101 14 [1,0,5,0,8,10,9,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step422620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step422621⟩, True.intro⟩, step422622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314639 : Forces 13 101 13 [1,0,5,0,8,10,9,3,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step385066
  decide +kernel

theorem step221473 : Forces 13 101 12 [1,0,5,0,8,10,9,3,0,7,4,2] [] Required := by
  refine advance 6 8 ?_ step314639
  decide +kernel

theorem step143628 : Forces 13 101 11 [1,0,5,0,8,10,9,3,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step221473
  decide +kernel

theorem step143629 : Forces 13 101 11 [1,0,5,0,8,0,9,3,10,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82876 : Forces 13 101 10 [1,0,5,0,8,0,9,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step143625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143626⟩, True.intro⟩, step143627⟩, True.intro⟩, step143628⟩, True.intro⟩, True.intro⟩, step143629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82877 : Forces 13 101 10 [1,0,5,0,8,0,0,3,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step39772 : Forces 13 101 9 [1,0,5,0,8,0,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step82872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82873⟩, True.intro⟩, step82874⟩, True.intro⟩, step82875⟩, step82876⟩, True.intro⟩, step82877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82878 : Forces 13 101 10 [1,0,5,0,0,8,0,3,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step82879 : Forces 13 101 10 [1,9,5,0,0,8,0,3,0,7,4,2] [] Required := by
  refine priced 2 [(1,p 0x992940839c6922106)] ?_
  decide +kernel

theorem step143630 : Forces 13 101 11 [1,0,5,9,0,8,0,3,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step143631 : Forces 13 101 11 [1,10,5,9,0,8,0,3,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143632 : Forces 13 101 11 [1,0,5,9,10,8,0,3,0,7,4,2] [] Required := by
  refine priced 10002 [(357,p 0x3262504c939841ca1ce4162882),(357,p 0x32625044839841ca1ce4162882),(715,p 0x1729282241cc20e5122082)] ?_
  decide +kernel

theorem step143633 : Forces 13 101 11 [1,0,5,9,0,8,10,3,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143634 : Forces 13 101 11 [1,0,5,9,0,8,0,3,10,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82880 : Forces 13 101 10 [1,0,5,9,0,8,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step143630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143631⟩, True.intro⟩, True.intro⟩, step143632⟩, True.intro⟩, step143633⟩, True.intro⟩, step143634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143635 : Forces 13 101 11 [1,0,5,0,9,8,0,3,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step143636 : Forces 13 101 11 [1,10,5,0,9,8,0,3,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step143637 : Forces 13 101 11 [1,0,5,10,9,8,0,3,0,7,4,2] [] Required := by
  refine priced 10002 [(357,p 0x3262504c939841ca1ce4162882),(357,p 0x32625044839841ca1ce4162882),(715,p 0x1729282241cc20e5122082)] ?_
  decide +kernel

theorem step143638 : Forces 13 101 11 [1,0,5,0,9,8,10,3,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step143639 : Forces 13 101 11 [1,0,5,0,9,8,0,3,10,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step82881 : Forces 13 101 10 [1,0,5,0,9,8,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step143635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143636⟩, True.intro⟩, step143637⟩, True.intro⟩, True.intro⟩, step143638⟩, True.intro⟩, step143639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82882 : Forces 13 101 10 [1,0,5,0,0,8,9,3,0,7,4,2] [] Required := by
  refine priced 10000 [(172,p 0xc98940c49c524c45120831a3082),(345,p 0xc98940c49c524c4511c83162882),(1380,p 0x264a5034910830e1882)] ?_
  decide +kernel

theorem step82883 : Forces 13 101 10 [1,0,5,0,0,8,0,3,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step39773 : Forces 13 101 9 [1,0,5,0,0,8,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step82878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82879⟩, True.intro⟩, step82880⟩, step82881⟩, True.intro⟩, step82882⟩, True.intro⟩, step82883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39774 : Forces 13 101 9 [1,0,5,0,0,0,8,3,0,7,4,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step39775 : Forces 13 101 9 [1,0,5,0,0,0,0,3,8,7,4,2] [] Required := by
  refine collision 7 9 9 11 11 ?_
  decide +kernel

theorem step17955 : Forces 13 101 8 [1,0,5,0,0,0,0,3,0,7,4,2] [] Required := by
  refine splitGap ?_ step39769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39770⟩, True.intro⟩, step39771⟩, step39772⟩, step39773⟩, step39774⟩, True.intro⟩, step39775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17956 : Forces 13 101 8 [1,0,0,5,0,0,0,3,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step82884 : Forces 13 101 10 [1,7,0,5,0,0,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step143640 : Forces 13 101 11 [1,7,9,5,0,0,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step143641 : Forces 13 101 11 [1,7,9,5,10,0,0,3,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a089a318a),(1,p 0x154c94a089a318a)] ?_
  decide +kernel

theorem step221474 : Forces 13 101 12 [1,7,9,5,0,10,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step221475 : Forces 13 101 12 [1,7,9,5,11,10,0,3,0,0,4,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step221476 : Forces 13 101 12 [1,7,9,5,0,10,11,3,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step221477 : Forces 13 101 12 [1,7,9,5,0,10,0,3,11,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step221478 : Forces 13 101 12 [1,7,9,5,0,10,0,3,0,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step143642 : Forces 13 101 11 [1,7,9,5,0,10,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221475⟩, True.intro⟩, step221476⟩, True.intro⟩, step221477⟩, step221478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143643 : Forces 13 101 11 [1,7,9,5,0,0,10,3,0,0,4,2] [] Required := by
  refine priced 9999 [(192,p 0x1964c4a0524e44d14a40a51852882942),(577,p 0x65525281293913452902946),(1346,p 0x65325281293913452902946),(385,p 0x32992940949c8962948),(192,p 0x32992940949c7962948)] ?_
  decide +kernel

theorem step221479 : Forces 13 101 12 [1,7,9,5,0,0,0,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step221480 : Forces 13 101 12 [1,7,9,5,11,0,0,3,10,0,4,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step314640 : Forces 13 101 13 [1,7,9,5,0,11,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step314641 : Forces 13 101 13 [1,7,9,5,12,11,0,3,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step314642 : Forces 13 101 13 [1,7,9,5,0,11,12,3,10,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa528294a)] ?_
  decide +kernel

theorem step314643 : Forces 13 101 13 [1,7,9,5,0,11,0,3,10,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221481 : Forces 13 101 12 [1,7,9,5,0,11,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314641⟩, True.intro⟩, step314642⟩, True.intro⟩, True.intro⟩, step314643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221482 : Forces 13 101 12 [1,7,9,5,0,0,11,3,10,0,4,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step221483 : Forces 13 101 12 [1,7,9,5,0,0,0,3,10,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step143644 : Forces 13 101 11 [1,7,9,5,0,0,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221480⟩, step221481⟩, step221482⟩, True.intro⟩, True.intro⟩, step221483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143645 : Forces 13 101 11 [1,7,9,5,0,0,0,3,0,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step82885 : Forces 13 101 10 [1,7,9,5,0,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143641⟩, step143642⟩, step143643⟩, True.intro⟩, step143644⟩, step143645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143646 : Forces 13 101 11 [1,7,0,5,9,0,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step143647 : Forces 13 101 11 [1,7,10,5,9,0,0,3,0,0,4,2] [] Required := by
  refine priced 5 [(1,p 0x32a9494134463143188)] ?_
  decide +kernel

theorem step221484 : Forces 13 101 12 [1,7,0,5,9,10,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step221485 : Forces 13 101 12 [1,7,11,5,9,10,0,3,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step221486 : Forces 13 101 12 [1,7,0,5,9,10,11,3,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step221487 : Forces 13 101 12 [1,7,0,5,9,10,0,3,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step314644 : Forces 13 101 13 [1,7,0,5,9,10,0,3,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step314645 : Forces 13 101 13 [1,7,12,5,9,10,0,3,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step314646 : Forces 13 101 13 [1,7,0,5,9,10,12,3,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step314647 : Forces 13 101 13 [1,7,0,5,9,10,0,3,12,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step221488 : Forces 13 101 12 [1,7,0,5,9,10,0,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step314644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314646⟩, True.intro⟩, step314647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143648 : Forces 13 101 11 [1,7,0,5,9,10,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221486⟩, True.intro⟩, step221487⟩, step221488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221489 : Forces 13 101 12 [1,7,0,5,9,0,10,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step314648 : Forces 13 101 13 [1,7,11,5,9,0,10,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step314649 : Forces 13 101 13 [1,7,11,5,9,12,10,3,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step314650 : Forces 13 101 13 [1,7,11,5,9,0,10,3,12,0,4,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step314651 : Forces 13 101 13 [1,7,11,5,9,0,10,3,0,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step221490 : Forces 13 101 12 [1,7,11,5,9,0,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314649⟩, True.intro⟩, True.intro⟩, step314650⟩, step314651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314652 : Forces 13 101 13 [1,7,0,5,9,11,10,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step314653 : Forces 13 101 13 [1,7,12,5,9,11,10,3,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step314654 : Forces 13 101 13 [1,7,0,5,9,11,10,3,12,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step440437 : Forces 13 101 16 [1,7,0,5,9,11,10,3,0,12,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440438 : Forces 13 101 16 [1,7,15,5,9,11,10,3,0,12,4,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step440439 : Forces 13 101 16 [1,7,0,5,9,11,10,3,15,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step422624 : Forces 13 101 15 [1,7,0,5,9,11,10,3,0,12,4,2] [] Required := by
  refine splitGap ?_ step440437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385067 : Forces 13 101 14 [1,7,0,5,9,11,10,3,0,12,4,2] [] Required := by
  refine advance 3 5 ?_ step422624
  decide +kernel

theorem step314655 : Forces 13 101 13 [1,7,0,5,9,11,10,3,0,12,4,2] [] Required := by
  refine advance 6 8 ?_ step385067
  decide +kernel

theorem step221491 : Forces 13 101 12 [1,7,0,5,9,11,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314654⟩, step314655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221492 : Forces 13 101 12 [1,7,0,5,9,0,10,3,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step314656 : Forces 13 101 13 [1,7,0,5,9,0,10,3,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step314657 : Forces 13 101 13 [1,7,12,5,9,0,10,3,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step447798 : Forces 13 101 17 [1,7,0,5,9,12,10,3,0,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447799 : Forces 13 101 17 [1,7,16,5,9,12,10,3,0,11,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step447800 : Forces 13 101 17 [1,7,0,5,9,12,10,3,16,11,4,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step440440 : Forces 13 101 16 [1,7,0,5,9,12,10,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step447798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422625 : Forces 13 101 15 [1,7,0,5,9,12,10,3,0,11,4,2] [] Required := by
  refine advance 9 11 ?_ step440440
  decide +kernel

theorem step385068 : Forces 13 101 14 [1,7,0,5,9,12,10,3,0,11,4,2] [] Required := by
  refine advance 3 5 ?_ step422625
  decide +kernel

theorem step314658 : Forces 13 101 13 [1,7,0,5,9,12,10,3,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step385068
  decide +kernel

theorem step314659 : Forces 13 101 13 [1,7,0,5,9,0,10,3,12,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step221493 : Forces 13 101 12 [1,7,0,5,9,0,10,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step314656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314657⟩, True.intro⟩, True.intro⟩, step314658⟩, True.intro⟩, True.intro⟩, step314659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143649 : Forces 13 101 11 [1,7,0,5,9,0,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221490⟩, True.intro⟩, True.intro⟩, step221491⟩, True.intro⟩, True.intro⟩, step221492⟩, step221493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221494 : Forces 13 101 12 [1,7,0,5,9,0,0,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step221495 : Forces 13 101 12 [1,7,11,5,9,0,0,3,10,0,4,2] [] Required := by
  refine priced 10003 [(769,p 0x32629231482699062873103186),(257,p 0x19314918a4134473143188),(769,p 0x294a22318c)] ?_
  decide +kernel

theorem step314660 : Forces 13 101 13 [1,7,0,5,9,11,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step314661 : Forces 13 101 13 [1,7,12,5,9,11,0,3,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step314662 : Forces 13 101 13 [1,7,0,5,9,11,12,3,10,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step314663 : Forces 13 101 13 [1,7,0,5,9,11,0,3,10,12,4,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step221496 : Forces 13 101 12 [1,7,0,5,9,11,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314662⟩, True.intro⟩, True.intro⟩, step314663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221497 : Forces 13 101 12 [1,7,0,5,9,0,11,3,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step221498 : Forces 13 101 12 [1,7,0,5,9,0,0,3,10,11,4,2] [] Required := by
  refine priced 9999 [(667,p 0x134c831439882c518828c2),(666,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step143650 : Forces 13 101 11 [1,7,0,5,9,0,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221495⟩, True.intro⟩, True.intro⟩, step221496⟩, step221497⟩, True.intro⟩, True.intro⟩, step221498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143651 : Forces 13 101 11 [1,7,0,5,9,0,0,3,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step82886 : Forces 13 101 10 [1,7,0,5,9,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143647⟩, True.intro⟩, True.intro⟩, step143648⟩, step143649⟩, True.intro⟩, step143650⟩, step143651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143652 : Forces 13 101 11 [1,7,0,5,0,9,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221499 : Forces 13 101 12 [1,7,10,5,0,9,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step221500 : Forces 13 101 12 [1,7,10,5,11,9,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step221501 : Forces 13 101 12 [1,7,10,5,0,9,11,3,0,0,4,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step314664 : Forces 13 101 13 [1,7,10,5,0,9,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step314665 : Forces 13 101 13 [1,7,10,5,12,9,0,3,11,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step314666 : Forces 13 101 13 [1,7,10,5,0,9,12,3,11,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step314667 : Forces 13 101 13 [1,7,10,5,0,9,0,3,11,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step221502 : Forces 13 101 12 [1,7,10,5,0,9,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314665⟩, True.intro⟩, step314666⟩, True.intro⟩, True.intro⟩, step314667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221503 : Forces 13 101 12 [1,7,10,5,0,9,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step143653 : Forces 13 101 11 [1,7,10,5,0,9,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221500⟩, True.intro⟩, step221501⟩, True.intro⟩, step221502⟩, step221503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221504 : Forces 13 101 12 [1,7,0,5,10,9,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step221505 : Forces 13 101 12 [1,7,11,5,10,9,0,3,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step314668 : Forces 13 101 13 [1,7,0,5,10,9,11,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step314669 : Forces 13 101 13 [1,7,12,5,10,9,11,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step314670 : Forces 13 101 13 [1,7,0,5,10,9,11,3,12,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step385069 : Forces 13 101 14 [1,7,0,5,10,9,11,3,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step385070 : Forces 13 101 14 [1,7,13,5,10,9,11,3,0,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step385071 : Forces 13 101 14 [1,7,0,5,10,9,11,3,13,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step314671 : Forces 13 101 13 [1,7,0,5,10,9,11,3,0,12,4,2] [] Required := by
  refine splitGap ?_ step385069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221506 : Forces 13 101 12 [1,7,0,5,10,9,11,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314669⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314670⟩, step314671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314672 : Forces 13 101 13 [1,7,0,5,10,9,0,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step314673 : Forces 13 101 13 [1,7,12,5,10,9,0,3,11,0,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step314674 : Forces 13 101 13 [1,7,0,5,10,9,12,3,11,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step385072 : Forces 13 101 14 [1,7,0,5,10,9,0,3,11,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step385073 : Forces 13 101 14 [1,7,13,5,10,9,0,3,11,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step385074 : Forces 13 101 14 [1,7,0,5,10,9,13,3,11,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step314675 : Forces 13 101 13 [1,7,0,5,10,9,0,3,11,12,4,2] [] Required := by
  refine splitGap ?_ step385072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221507 : Forces 13 101 12 [1,7,0,5,10,9,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314674⟩, True.intro⟩, True.intro⟩, step314675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221508 : Forces 13 101 12 [1,7,0,5,10,9,0,3,0,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step143654 : Forces 13 101 11 [1,7,0,5,10,9,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221506⟩, True.intro⟩, step221507⟩, step221508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221509 : Forces 13 101 12 [1,7,0,5,0,9,10,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step221510 : Forces 13 101 12 [1,7,11,5,0,9,10,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step314676 : Forces 13 101 13 [1,7,0,5,11,9,10,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step314677 : Forces 13 101 13 [1,7,12,5,11,9,10,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step314678 : Forces 13 101 13 [1,7,0,5,11,9,10,3,12,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step314679 : Forces 13 101 13 [1,7,0,5,11,9,10,3,0,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step221511 : Forces 13 101 12 [1,7,0,5,11,9,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step314676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314678⟩, step314679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314680 : Forces 13 101 13 [1,7,0,5,0,9,10,3,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step314681 : Forces 13 101 13 [1,7,12,5,0,9,10,3,11,0,4,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step314682 : Forces 13 101 13 [1,7,0,5,12,9,10,3,11,0,4,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step314683 : Forces 13 101 13 [1,7,0,5,0,9,10,3,11,12,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step221512 : Forces 13 101 12 [1,7,0,5,0,9,10,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step314680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314681⟩, True.intro⟩, step314682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314684 : Forces 13 101 13 [1,7,0,5,0,9,10,3,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314685 : Forces 13 101 13 [1,7,12,5,0,9,10,3,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step314686 : Forces 13 101 13 [1,7,0,5,12,9,10,3,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step314687 : Forces 13 101 13 [1,7,0,5,0,9,10,3,12,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step221513 : Forces 13 101 12 [1,7,0,5,0,9,10,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step314684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314685⟩, True.intro⟩, step314686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143655 : Forces 13 101 11 [1,7,0,5,0,9,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221510⟩, True.intro⟩, step221511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221512⟩, step221513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221514 : Forces 13 101 12 [1,7,0,5,0,9,0,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step314688 : Forces 13 101 13 [1,7,11,5,0,9,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step314689 : Forces 13 101 13 [1,7,11,5,12,9,0,3,10,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step314690 : Forces 13 101 13 [1,7,11,5,0,9,12,3,10,0,4,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step314691 : Forces 13 101 13 [1,7,11,5,0,9,0,3,10,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step221515 : Forces 13 101 12 [1,7,11,5,0,9,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314689⟩, True.intro⟩, step314690⟩, True.intro⟩, True.intro⟩, step314691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314692 : Forces 13 101 13 [1,7,0,5,11,9,0,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step314693 : Forces 13 101 13 [1,7,12,5,11,9,0,3,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step314694 : Forces 13 101 13 [1,7,0,5,11,9,12,3,10,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step314695 : Forces 13 101 13 [1,7,0,5,11,9,0,3,10,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step221516 : Forces 13 101 12 [1,7,0,5,11,9,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314694⟩, True.intro⟩, True.intro⟩, step314695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314696 : Forces 13 101 13 [1,7,0,5,0,9,11,3,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step314697 : Forces 13 101 13 [1,7,12,5,0,9,11,3,10,0,4,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step314698 : Forces 13 101 13 [1,7,0,5,12,9,11,3,10,0,4,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step314699 : Forces 13 101 13 [1,7,0,5,0,9,11,3,10,12,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step221517 : Forces 13 101 12 [1,7,0,5,0,9,11,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step314696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314697⟩, True.intro⟩, step314698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221518 : Forces 13 101 12 [1,7,0,5,0,9,0,3,10,11,4,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step143656 : Forces 13 101 11 [1,7,0,5,0,9,0,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221515⟩, True.intro⟩, step221516⟩, True.intro⟩, step221517⟩, True.intro⟩, True.intro⟩, step221518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221519 : Forces 13 101 12 [1,7,0,5,0,9,0,3,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221520 : Forces 13 101 12 [1,7,11,5,0,9,0,3,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step221521 : Forces 13 101 12 [1,7,0,5,11,9,0,3,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step221522 : Forces 13 101 12 [1,7,0,5,0,9,11,3,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step221523 : Forces 13 101 12 [1,7,0,5,0,9,0,3,11,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143657 : Forces 13 101 11 [1,7,0,5,0,9,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step221519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221520⟩, True.intro⟩, step221521⟩, True.intro⟩, step221522⟩, True.intro⟩, step221523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82887 : Forces 13 101 10 [1,7,0,5,0,9,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143653⟩, True.intro⟩, step143654⟩, True.intro⟩, step143655⟩, True.intro⟩, step143656⟩, step143657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143658 : Forces 13 101 11 [1,7,0,5,0,0,9,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step143659 : Forces 13 101 11 [1,7,10,5,0,0,9,3,0,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x65525281293913452902946),(2,p 0x65325281293913452902946),(1,p 0x32992940949c8962948),(1,p 0x194c94a06962948)] ?_
  decide +kernel

theorem step221524 : Forces 13 101 12 [1,7,0,5,10,0,9,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step385075 : Forces 13 101 14 [1,7,11,5,10,0,9,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step385076 : Forces 13 101 14 [1,7,11,5,10,13,9,3,0,0,4,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step385077 : Forces 13 101 14 [1,7,11,5,10,0,9,3,13,0,4,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step385078 : Forces 13 101 14 [1,7,11,5,10,0,9,3,0,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step314700 : Forces 13 101 13 [1,7,11,5,10,0,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385076⟩, True.intro⟩, True.intro⟩, step385077⟩, step385078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221525 : Forces 13 101 12 [1,7,11,5,10,0,9,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step314700
  decide +kernel

theorem step385079 : Forces 13 101 14 [1,7,0,5,10,11,9,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step385080 : Forces 13 101 14 [1,7,13,5,10,11,9,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step385081 : Forces 13 101 14 [1,7,0,5,10,11,9,3,13,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step422626 : Forces 13 101 15 [1,7,0,5,10,11,9,3,0,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422627 : Forces 13 101 15 [1,7,14,5,10,11,9,3,0,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step422628 : Forces 13 101 15 [1,7,0,5,10,11,9,3,14,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step385082 : Forces 13 101 14 [1,7,0,5,10,11,9,3,0,13,4,2] [] Required := by
  refine splitGap ?_ step422626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314701 : Forces 13 101 13 [1,7,0,5,10,11,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385081⟩, step385082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221526 : Forces 13 101 12 [1,7,0,5,10,11,9,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step314701
  decide +kernel

theorem step385083 : Forces 13 101 14 [1,7,0,5,10,0,9,3,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step447801 : Forces 13 101 17 [1,7,13,5,10,0,9,3,11,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step447802 : Forces 13 101 17 [1,7,13,5,10,16,9,3,11,0,4,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step447803 : Forces 13 101 17 [1,7,13,5,10,0,9,3,11,16,4,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step440441 : Forces 13 101 16 [1,7,13,5,10,0,9,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step447801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422629 : Forces 13 101 15 [1,7,13,5,10,0,9,3,11,0,4,2] [] Required := by
  refine advance 3 5 ?_ step440441
  decide +kernel

theorem step385084 : Forces 13 101 14 [1,7,13,5,10,0,9,3,11,0,4,2] [] Required := by
  refine advance 7 9 ?_ step422629
  decide +kernel

theorem step385085 : Forces 13 101 14 [1,7,0,5,10,13,9,3,11,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step385086 : Forces 13 101 14 [1,7,0,5,10,0,9,3,11,13,4,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step314702 : Forces 13 101 13 [1,7,0,5,10,0,9,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step385083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385084⟩, True.intro⟩, True.intro⟩, step385085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221527 : Forces 13 101 12 [1,7,0,5,10,0,9,3,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step314702
  decide +kernel

theorem step221528 : Forces 13 101 12 [1,7,0,5,10,0,9,3,0,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step143660 : Forces 13 101 11 [1,7,0,5,10,0,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221525⟩, True.intro⟩, True.intro⟩, step221526⟩, True.intro⟩, True.intro⟩, step221527⟩, step221528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221529 : Forces 13 101 12 [1,7,0,5,0,10,9,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step221530 : Forces 13 101 12 [1,7,11,5,0,10,9,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step385087 : Forces 13 101 14 [1,7,0,5,11,10,9,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step385088 : Forces 13 101 14 [1,7,13,5,11,10,9,3,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step385089 : Forces 13 101 14 [1,7,0,5,11,10,9,3,13,0,4,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step385090 : Forces 13 101 14 [1,7,0,5,11,10,9,3,0,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step314703 : Forces 13 101 13 [1,7,0,5,11,10,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385089⟩, step385090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221531 : Forces 13 101 12 [1,7,0,5,11,10,9,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step314703
  decide +kernel

theorem step385091 : Forces 13 101 14 [1,7,0,5,0,10,9,3,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step440442 : Forces 13 101 16 [1,7,13,5,0,10,9,3,11,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step440443 : Forces 13 101 16 [1,7,13,5,15,10,9,3,11,0,4,2] [] Required := by
  refine collision 2 5 5 9 33 ?_
  decide +kernel

theorem step440444 : Forces 13 101 16 [1,7,13,5,0,10,9,3,11,15,4,2] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step422630 : Forces 13 101 15 [1,7,13,5,0,10,9,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step440442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385092 : Forces 13 101 14 [1,7,13,5,0,10,9,3,11,0,4,2] [] Required := by
  refine advance 7 9 ?_ step422630
  decide +kernel

theorem step385093 : Forces 13 101 14 [1,7,0,5,13,10,9,3,11,0,4,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step385094 : Forces 13 101 14 [1,7,0,5,0,10,9,3,11,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step314704 : Forces 13 101 13 [1,7,0,5,0,10,9,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step385091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385092⟩, True.intro⟩, step385093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221532 : Forces 13 101 12 [1,7,0,5,0,10,9,3,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step314704
  decide +kernel

theorem step385095 : Forces 13 101 14 [1,7,0,5,0,10,9,3,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step422631 : Forces 13 101 15 [1,7,13,5,0,10,9,3,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step422632 : Forces 13 101 15 [1,7,13,5,14,10,9,3,0,11,4,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step422633 : Forces 13 101 15 [1,7,13,5,0,10,9,3,14,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step385096 : Forces 13 101 14 [1,7,13,5,0,10,9,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step422631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422634 : Forces 13 101 15 [1,7,0,5,13,10,9,3,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422635 : Forces 13 101 15 [1,7,14,5,13,10,9,3,0,11,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step422636 : Forces 13 101 15 [1,7,0,5,13,10,9,3,14,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step385097 : Forces 13 101 14 [1,7,0,5,13,10,9,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step422634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385098 : Forces 13 101 14 [1,7,0,5,0,10,9,3,13,11,4,2] [] Required := by
  refine priced 9999 [(769,p 0x2241482c518828c2),(513,p 0x1a294824418820c2)] ?_
  decide +kernel

theorem step314705 : Forces 13 101 13 [1,7,0,5,0,10,9,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step385095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385096⟩, True.intro⟩, step385097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221533 : Forces 13 101 12 [1,7,0,5,0,10,9,3,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step314705
  decide +kernel

theorem step143661 : Forces 13 101 11 [1,7,0,5,0,10,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221530⟩, True.intro⟩, step221531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221532⟩, step221533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221534 : Forces 13 101 12 [1,7,0,5,0,0,9,3,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step422637 : Forces 13 101 15 [1,7,11,5,0,0,9,3,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step422638 : Forces 13 101 15 [1,7,11,5,14,0,9,3,10,0,4,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step422639 : Forces 13 101 15 [1,7,11,5,0,14,9,3,10,0,4,2] [] Required := by
  refine collision 1 4 5 7 23 ?_
  decide +kernel

theorem step422640 : Forces 13 101 15 [1,7,11,5,0,0,9,3,10,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step385099 : Forces 13 101 14 [1,7,11,5,0,0,9,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step422637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422638⟩, step422639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314706 : Forces 13 101 13 [1,7,11,5,0,0,9,3,10,0,4,2] [] Required := by
  refine advance 7 9 ?_ step385099
  decide +kernel

theorem step221535 : Forces 13 101 12 [1,7,11,5,0,0,9,3,10,0,4,2] [] Required := by
  refine advance 6 8 ?_ step314706
  decide +kernel

theorem step221536 : Forces 13 101 12 [1,7,0,5,11,0,9,3,10,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e4c9314418834518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step422641 : Forces 13 101 15 [1,7,0,5,0,11,9,3,10,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step422642 : Forces 13 101 15 [1,7,14,5,0,11,9,3,10,0,4,2] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step440445 : Forces 13 101 16 [1,7,0,5,14,11,9,3,10,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440446 : Forces 13 101 16 [1,7,15,5,14,11,9,3,10,0,4,2] [] Required := by
  refine collision 1 3 6 9 22 ?_
  decide +kernel

theorem step440447 : Forces 13 101 16 [1,7,0,5,14,11,9,3,10,15,4,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step422643 : Forces 13 101 15 [1,7,0,5,14,11,9,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step440445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422644 : Forces 13 101 15 [1,7,0,5,0,11,9,3,10,14,4,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step385100 : Forces 13 101 14 [1,7,0,5,0,11,9,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step422641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422642⟩, True.intro⟩, step422643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314707 : Forces 13 101 13 [1,7,0,5,0,11,9,3,10,0,4,2] [] Required := by
  refine advance 7 9 ?_ step385100
  decide +kernel

theorem step221537 : Forces 13 101 12 [1,7,0,5,0,11,9,3,10,0,4,2] [] Required := by
  refine advance 6 8 ?_ step314707
  decide +kernel

theorem step221538 : Forces 13 101 12 [1,7,0,5,0,0,9,3,10,11,4,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step143662 : Forces 13 101 11 [1,7,0,5,0,0,9,3,10,0,4,2] [] Required := by
  refine splitGap ?_ step221534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221535⟩, True.intro⟩, step221536⟩, step221537⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221539 : Forces 13 101 12 [1,7,0,5,0,0,9,3,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step221540 : Forces 13 101 12 [1,7,11,5,0,0,9,3,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step221541 : Forces 13 101 12 [1,7,0,5,11,0,9,3,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step385101 : Forces 13 101 14 [1,7,0,5,0,11,9,3,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step385102 : Forces 13 101 14 [1,7,13,5,0,11,9,3,0,10,4,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step440448 : Forces 13 101 16 [1,7,0,5,13,11,9,3,0,10,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440449 : Forces 13 101 16 [1,7,15,5,13,11,9,3,0,10,4,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step440450 : Forces 13 101 16 [1,7,0,5,13,11,9,3,15,10,4,2] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step422645 : Forces 13 101 15 [1,7,0,5,13,11,9,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step440448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385103 : Forces 13 101 14 [1,7,0,5,13,11,9,3,0,10,4,2] [] Required := by
  refine advance 9 11 ?_ step422645
  decide +kernel

theorem step385104 : Forces 13 101 14 [1,7,0,5,0,11,9,3,13,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step314708 : Forces 13 101 13 [1,7,0,5,0,11,9,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step385101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385102⟩, True.intro⟩, step385103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221542 : Forces 13 101 12 [1,7,0,5,0,11,9,3,0,10,4,2] [] Required := by
  refine advance 6 8 ?_ step314708
  decide +kernel

theorem step221543 : Forces 13 101 12 [1,7,0,5,0,0,9,3,11,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143663 : Forces 13 101 11 [1,7,0,5,0,0,9,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step221539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221540⟩, True.intro⟩, step221541⟩, step221542⟩, True.intro⟩, True.intro⟩, step221543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82888 : Forces 13 101 10 [1,7,0,5,0,0,9,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143659⟩, True.intro⟩, step143660⟩, step143661⟩, True.intro⟩, True.intro⟩, step143662⟩, step143663⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
