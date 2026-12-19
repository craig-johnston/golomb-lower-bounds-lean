import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30897 : Forces 13 101 9 [1,0,6,0,0,4,0,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step120411 : Forces 13 101 11 [1,8,6,0,0,4,0,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step191735 : Forces 13 101 12 [1,8,6,10,0,4,0,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step191736 : Forces 13 101 12 [1,8,6,10,11,4,0,7,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step191737 : Forces 13 101 12 [1,8,6,10,0,4,11,7,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step279760 : Forces 13 101 13 [1,8,6,10,0,4,0,7,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279761 : Forces 13 101 13 [1,8,6,10,12,4,0,7,11,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step279762 : Forces 13 101 13 [1,8,6,10,0,4,12,7,11,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step279763 : Forces 13 101 13 [1,8,6,10,0,4,0,7,11,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step191738 : Forces 13 101 12 [1,8,6,10,0,4,0,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step279760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279761⟩, True.intro⟩, step279762⟩, True.intro⟩, True.intro⟩, step279763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191739 : Forces 13 101 12 [1,8,6,10,0,4,0,7,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step120412 : Forces 13 101 11 [1,8,6,10,0,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step191735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191736⟩, True.intro⟩, step191737⟩, True.intro⟩, step191738⟩, step191739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120413 : Forces 13 101 11 [1,8,6,0,10,4,0,7,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step120414 : Forces 13 101 11 [1,8,6,0,0,4,10,7,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step191740 : Forces 13 101 12 [1,8,6,0,0,4,0,7,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step191741 : Forces 13 101 12 [1,8,6,11,0,4,0,7,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step191742 : Forces 13 101 12 [1,8,6,0,11,4,0,7,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step191743 : Forces 13 101 12 [1,8,6,0,0,4,11,7,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step191744 : Forces 13 101 12 [1,8,6,0,0,4,0,7,10,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x4473986922106),(1,p 0x739c6922106)] ?_
  decide +kernel

theorem step120415 : Forces 13 101 11 [1,8,6,0,0,4,0,7,10,0,2,3] [] Required := by
  refine splitGap ?_ step191740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191741⟩, step191742⟩, True.intro⟩, step191743⟩, True.intro⟩, True.intro⟩, step191744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120416 : Forces 13 101 11 [1,8,6,0,0,4,0,7,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65446 : Forces 13 101 10 [1,8,6,0,0,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step120411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120412⟩, step120413⟩, True.intro⟩, step120414⟩, True.intro⟩, step120415⟩, step120416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30898 : Forces 13 101 9 [1,8,6,0,0,4,0,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65446
  decide +kernel

theorem step65447 : Forces 13 101 10 [1,0,6,8,0,4,0,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step191745 : Forces 13 101 12 [1,9,6,8,0,4,0,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step191746 : Forces 13 101 12 [1,9,6,8,11,4,0,7,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step191747 : Forces 13 101 12 [1,9,6,8,0,4,11,7,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step279764 : Forces 13 101 13 [1,9,6,8,0,4,0,7,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279765 : Forces 13 101 13 [1,9,6,8,12,4,0,7,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step279766 : Forces 13 101 13 [1,9,6,8,0,4,12,7,11,0,2,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step279767 : Forces 13 101 13 [1,9,6,8,0,4,0,7,11,12,2,3] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step191748 : Forces 13 101 12 [1,9,6,8,0,4,0,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step279764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279765⟩, True.intro⟩, step279766⟩, True.intro⟩, True.intro⟩, step279767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191749 : Forces 13 101 12 [1,9,6,8,0,4,0,7,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120417 : Forces 13 101 11 [1,9,6,8,0,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step191745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191746⟩, True.intro⟩, step191747⟩, True.intro⟩, step191748⟩, step191749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65448 : Forces 13 101 10 [1,9,6,8,0,4,0,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120417
  decide +kernel

theorem step65449 : Forces 13 101 10 [1,0,6,8,9,4,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step120418 : Forces 13 101 11 [1,0,6,8,0,4,9,7,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step120419 : Forces 13 101 11 [1,10,6,8,0,4,9,7,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step120420 : Forces 13 101 11 [1,0,6,8,10,4,9,7,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step120421 : Forces 13 101 11 [1,0,6,8,0,4,9,7,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step120422 : Forces 13 101 11 [1,0,6,8,0,4,9,7,0,10,2,3] [] Required := by
  refine priced 9998 [(694,p 0x64c4a0524e252622394818a3122082),(139,p 0x325a50252722394818a3122082),(1250,p 0x4a5218a50e1882)] ?_
  decide +kernel

theorem step65450 : Forces 13 101 10 [1,0,6,8,0,4,9,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step120418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120419⟩, True.intro⟩, True.intro⟩, step120420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120421⟩, step120422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120423 : Forces 13 101 11 [1,0,6,8,0,4,0,7,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step120424 : Forces 13 101 11 [1,10,6,8,0,4,0,7,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step120425 : Forces 13 101 11 [1,0,6,8,10,4,0,7,9,0,2,3] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step120426 : Forces 13 101 11 [1,0,6,8,0,4,10,7,9,0,2,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step120427 : Forces 13 101 11 [1,0,6,8,0,4,0,7,9,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step65451 : Forces 13 101 10 [1,0,6,8,0,4,0,7,9,0,2,3] [] Required := by
  refine splitGap ?_ step120423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120424⟩, True.intro⟩, True.intro⟩, step120425⟩, True.intro⟩, step120426⟩, True.intro⟩, True.intro⟩, step120427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65452 : Forces 13 101 10 [1,0,6,8,0,4,0,7,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step30899 : Forces 13 101 9 [1,0,6,8,0,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step65447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65448⟩, True.intro⟩, True.intro⟩, step65449⟩, True.intro⟩, step65450⟩, True.intro⟩, step65451⟩, step65452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65453 : Forces 13 101 10 [1,0,6,0,8,4,0,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step191750 : Forces 13 101 12 [1,9,6,0,8,4,0,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step191751 : Forces 13 101 12 [1,9,6,11,8,4,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step191752 : Forces 13 101 12 [1,9,6,0,8,4,11,7,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step363522 : Forces 13 101 14 [1,9,6,0,8,4,0,7,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363523 : Forces 13 101 14 [1,9,6,13,8,4,0,7,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step411380 : Forces 13 101 15 [1,9,6,0,8,4,13,7,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411381 : Forces 13 101 15 [1,9,6,14,8,4,13,7,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step411382 : Forces 13 101 15 [1,9,6,0,8,4,13,7,11,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step363524 : Forces 13 101 14 [1,9,6,0,8,4,13,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step411380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363525 : Forces 13 101 14 [1,9,6,0,8,4,0,7,11,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step279768 : Forces 13 101 13 [1,9,6,0,8,4,0,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step363522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363523⟩, True.intro⟩, True.intro⟩, step363524⟩, True.intro⟩, True.intro⟩, step363525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191753 : Forces 13 101 12 [1,9,6,0,8,4,0,7,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279768
  decide +kernel

theorem step191754 : Forces 13 101 12 [1,9,6,0,8,4,0,7,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120428 : Forces 13 101 11 [1,9,6,0,8,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step191750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191751⟩, True.intro⟩, True.intro⟩, step191752⟩, True.intro⟩, step191753⟩, step191754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65454 : Forces 13 101 10 [1,9,6,0,8,4,0,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120428
  decide +kernel

theorem step65455 : Forces 13 101 10 [1,0,6,9,8,4,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step65456 : Forces 13 101 10 [1,0,6,0,8,4,9,7,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step120429 : Forces 13 101 11 [1,0,6,0,8,4,0,7,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step120430 : Forces 13 101 11 [1,10,6,0,8,4,0,7,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step120431 : Forces 13 101 11 [1,0,6,10,8,4,0,7,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step120432 : Forces 13 101 11 [1,0,6,0,8,4,10,7,9,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120433 : Forces 13 101 11 [1,0,6,0,8,4,0,7,9,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65457 : Forces 13 101 10 [1,0,6,0,8,4,0,7,9,0,2,3] [] Required := by
  refine splitGap ?_ step120429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120430⟩, True.intro⟩, step120431⟩, True.intro⟩, True.intro⟩, step120432⟩, True.intro⟩, True.intro⟩, step120433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120434 : Forces 13 101 11 [1,0,6,0,8,4,0,7,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step120435 : Forces 13 101 11 [1,10,6,0,8,4,0,7,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step120436 : Forces 13 101 11 [1,0,6,10,8,4,0,7,0,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step120437 : Forces 13 101 11 [1,0,6,0,8,4,10,7,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step120438 : Forces 13 101 11 [1,0,6,0,8,4,0,7,10,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x1320e610728d1883122082),(1,p 0x10738910830e1882),(1,p 0x39ce)] ?_
  decide +kernel

theorem step65458 : Forces 13 101 10 [1,0,6,0,8,4,0,7,0,9,2,3] [] Required := by
  refine splitGap ?_ step120434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120435⟩, True.intro⟩, step120436⟩, True.intro⟩, True.intro⟩, step120437⟩, True.intro⟩, step120438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30900 : Forces 13 101 9 [1,0,6,0,8,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step65453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65454⟩, True.intro⟩, step65455⟩, True.intro⟩, True.intro⟩, step65456⟩, True.intro⟩, step65457⟩, step65458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65459 : Forces 13 101 10 [1,0,6,0,0,4,8,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step65460 : Forces 13 101 10 [1,9,6,0,0,4,8,7,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step65461 : Forces 13 101 10 [1,0,6,9,0,4,8,7,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step65462 : Forces 13 101 10 [1,0,6,0,9,4,8,7,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step65463 : Forces 13 101 10 [1,0,6,0,0,4,8,7,9,0,2,3] [] Required := by
  refine priced 10007 [(455,p 0x19314918a40c51c628c4d120831a3082),(1022,p 0x629434910830e1882),(114,p 0x529434910830e1882),(454,p 0x10840a1082)] ?_
  decide +kernel

theorem step65464 : Forces 13 101 10 [1,0,6,0,0,4,8,7,0,9,2,3] [] Required := by
  refine priced 10000 [(714,p 0xc98940b49c4a4c44f1c83122082),(1429,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step30901 : Forces 13 101 9 [1,0,6,0,0,4,8,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step65459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65460⟩, True.intro⟩, step65461⟩, step65462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65463⟩, step65464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65465 : Forces 13 101 10 [1,0,6,0,0,4,0,7,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step65466 : Forces 13 101 10 [1,9,6,0,0,4,0,7,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step65467 : Forces 13 101 10 [1,0,6,9,0,4,0,7,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step120439 : Forces 13 101 11 [1,0,6,0,9,4,0,7,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step279769 : Forces 13 101 13 [1,10,6,0,9,4,0,7,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step279770 : Forces 13 101 13 [1,10,6,12,9,4,0,7,8,0,2,3] [] Required := by
  refine priced 41 [(3,p 0xc98a48c520992730939439c8),(1,p 0xc98a48c520992730839439c8),(1,p 0x192d491e39cc)] ?_
  decide +kernel

theorem step279771 : Forces 13 101 13 [1,10,6,0,9,4,12,7,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step279772 : Forces 13 101 13 [1,10,6,0,9,4,0,7,8,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191755 : Forces 13 101 12 [1,10,6,0,9,4,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step279769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279770⟩, True.intro⟩, True.intro⟩, step279771⟩, True.intro⟩, True.intro⟩, step279772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120440 : Forces 13 101 11 [1,10,6,0,9,4,0,7,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step191755
  decide +kernel

theorem step120441 : Forces 13 101 11 [1,0,6,10,9,4,0,7,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step120442 : Forces 13 101 11 [1,0,6,0,9,4,10,7,8,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120443 : Forces 13 101 11 [1,0,6,0,9,4,0,7,8,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step65468 : Forces 13 101 10 [1,0,6,0,9,4,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step120439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120440⟩, True.intro⟩, step120441⟩, True.intro⟩, True.intro⟩, step120442⟩, True.intro⟩, True.intro⟩, step120443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120444 : Forces 13 101 11 [1,0,6,0,0,4,9,7,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step120445 : Forces 13 101 11 [1,10,6,0,0,4,9,7,8,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step120446 : Forces 13 101 11 [1,0,6,10,0,4,9,7,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step120447 : Forces 13 101 11 [1,0,6,0,10,4,9,7,8,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120448 : Forces 13 101 11 [1,0,6,0,0,4,9,7,8,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step65469 : Forces 13 101 10 [1,0,6,0,0,4,9,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step120444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120445⟩, True.intro⟩, step120446⟩, step120447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65470 : Forces 13 101 10 [1,0,6,0,0,4,0,7,8,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step30902 : Forces 13 101 9 [1,0,6,0,0,4,0,7,8,0,2,3] [] Required := by
  refine splitGap ?_ step65465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65466⟩, True.intro⟩, step65467⟩, step65468⟩, True.intro⟩, step65469⟩, True.intro⟩, True.intro⟩, step65470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65471 : Forces 13 101 10 [1,0,6,0,0,4,0,7,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step65472 : Forces 13 101 10 [1,9,6,0,0,4,0,7,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step191756 : Forces 13 101 12 [1,0,6,9,0,4,0,7,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step191757 : Forces 13 101 12 [1,11,6,9,0,4,0,7,0,8,2,3] [] Required := by
  refine priced 9 [(1,p 0x192d282241cc3c62902946),(1,p 0x4a52447398314a),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step191758 : Forces 13 101 12 [1,0,6,9,11,4,0,7,0,8,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step191759 : Forces 13 101 12 [1,0,6,9,0,4,11,7,0,8,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step191760 : Forces 13 101 12 [1,0,6,9,0,4,0,7,11,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step120449 : Forces 13 101 11 [1,0,6,9,0,4,0,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step191756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step191757⟩, True.intro⟩, True.intro⟩, step191758⟩, True.intro⟩, step191759⟩, True.intro⟩, step191760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65473 : Forces 13 101 10 [1,0,6,9,0,4,0,7,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step120449
  decide +kernel

theorem step65474 : Forces 13 101 10 [1,0,6,0,9,4,0,7,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step65475 : Forces 13 101 10 [1,0,6,0,0,4,9,7,0,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step65476 : Forces 13 101 10 [1,0,6,0,0,4,0,7,9,8,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step30903 : Forces 13 101 9 [1,0,6,0,0,4,0,7,0,8,2,3] [] Required := by
  refine splitGap ?_ step65471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65472⟩, True.intro⟩, step65473⟩, step65474⟩, True.intro⟩, step65475⟩, True.intro⟩, step65476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14109 : Forces 13 101 8 [1,0,6,0,0,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step30897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30898⟩, True.intro⟩, step30899⟩, step30900⟩, True.intro⟩, step30901⟩, True.intro⟩, step30902⟩, step30903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30904 : Forces 13 101 9 [1,0,6,0,0,4,0,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step120450 : Forces 13 101 11 [1,8,6,0,0,4,0,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step191761 : Forces 13 101 12 [1,8,6,10,0,4,0,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step191762 : Forces 13 101 12 [1,8,6,10,11,4,0,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step191763 : Forces 13 101 12 [1,8,6,10,0,4,11,0,7,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step279773 : Forces 13 101 13 [1,8,6,10,0,4,0,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step279774 : Forces 13 101 13 [1,8,6,10,12,4,0,11,7,0,2,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step279775 : Forces 13 101 13 [1,8,6,10,0,4,12,11,7,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step279776 : Forces 13 101 13 [1,8,6,10,0,4,0,11,7,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step191764 : Forces 13 101 12 [1,8,6,10,0,4,0,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step279773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step279774⟩, True.intro⟩, step279775⟩, True.intro⟩, True.intro⟩, step279776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191765 : Forces 13 101 12 [1,8,6,10,0,4,0,0,7,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step120451 : Forces 13 101 11 [1,8,6,10,0,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step191761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step191762⟩, True.intro⟩, step191763⟩, step191764⟩, True.intro⟩, step191765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120452 : Forces 13 101 11 [1,8,6,0,10,4,0,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step120453 : Forces 13 101 11 [1,8,6,0,0,4,10,0,7,0,2,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step191766 : Forces 13 101 12 [1,8,6,0,0,4,0,10,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step191767 : Forces 13 101 12 [1,8,6,11,0,4,0,10,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step191768 : Forces 13 101 12 [1,8,6,0,11,4,0,10,7,0,2,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step191769 : Forces 13 101 12 [1,8,6,0,0,4,11,10,7,0,2,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step191770 : Forces 13 101 12 [1,8,6,0,0,4,0,10,7,11,2,3] [] Required := by
  refine priced 4 [(1,p 0x4473986922106),(1,p 0x739c6922106)] ?_
  decide +kernel

theorem step120454 : Forces 13 101 11 [1,8,6,0,0,4,0,10,7,0,2,3] [] Required := by
  refine splitGap ?_ step191766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191767⟩, step191768⟩, True.intro⟩, step191769⟩, True.intro⟩, True.intro⟩, step191770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120455 : Forces 13 101 11 [1,8,6,0,0,4,0,0,7,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step65477 : Forces 13 101 10 [1,8,6,0,0,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step120450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step120451⟩, step120452⟩, True.intro⟩, step120453⟩, step120454⟩, True.intro⟩, step120455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30905 : Forces 13 101 9 [1,8,6,0,0,4,0,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65477
  decide +kernel

theorem step30906 : Forces 13 101 9 [1,0,6,8,0,4,0,0,7,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x3262925d324e61e314818a3122082),(1,p 0x3262924d324e61e314818a3122082),(1,p 0x3262924d320e61e314814a3122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step65478 : Forces 13 101 10 [1,0,6,0,8,4,0,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step191771 : Forces 13 101 12 [1,9,6,0,8,4,0,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step191772 : Forces 13 101 12 [1,9,6,11,8,4,0,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step191773 : Forces 13 101 12 [1,9,6,0,8,4,11,0,7,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step363526 : Forces 13 101 14 [1,9,6,0,8,4,0,11,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363527 : Forces 13 101 14 [1,9,6,13,8,4,0,11,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step411383 : Forces 13 101 15 [1,9,6,0,8,4,13,11,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411384 : Forces 13 101 15 [1,9,6,14,8,4,13,11,7,0,2,3] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step411385 : Forces 13 101 15 [1,9,6,0,8,4,13,11,7,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step363528 : Forces 13 101 14 [1,9,6,0,8,4,13,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step411383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363529 : Forces 13 101 14 [1,9,6,0,8,4,0,11,7,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step279777 : Forces 13 101 13 [1,9,6,0,8,4,0,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step363526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363527⟩, True.intro⟩, True.intro⟩, step363528⟩, True.intro⟩, True.intro⟩, step363529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191774 : Forces 13 101 12 [1,9,6,0,8,4,0,11,7,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279777
  decide +kernel

theorem step191775 : Forces 13 101 12 [1,9,6,0,8,4,0,0,7,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120456 : Forces 13 101 11 [1,9,6,0,8,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step191771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191772⟩, True.intro⟩, True.intro⟩, step191773⟩, step191774⟩, True.intro⟩, step191775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65479 : Forces 13 101 10 [1,9,6,0,8,4,0,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120456
  decide +kernel

theorem step65480 : Forces 13 101 10 [1,0,6,9,8,4,0,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step120457 : Forces 13 101 11 [1,0,6,0,8,4,9,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step411386 : Forces 13 101 15 [1,10,6,0,8,4,9,0,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411387 : Forces 13 101 15 [1,10,6,14,8,4,9,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411388 : Forces 13 101 15 [1,10,6,0,8,4,9,14,7,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step411389 : Forces 13 101 15 [1,10,6,0,8,4,9,0,7,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step363530 : Forces 13 101 14 [1,10,6,0,8,4,9,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step411386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411388⟩, True.intro⟩, step411389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279778 : Forces 13 101 13 [1,10,6,0,8,4,9,0,7,0,2,3] [] Required := by
  refine advance 5 7 ?_ step363530
  decide +kernel

theorem step191776 : Forces 13 101 12 [1,10,6,0,8,4,9,0,7,0,2,3] [] Required := by
  refine advance 4 6 ?_ step279778
  decide +kernel

theorem step120458 : Forces 13 101 11 [1,10,6,0,8,4,9,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step191776
  decide +kernel

theorem step120459 : Forces 13 101 11 [1,0,6,10,8,4,9,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step120460 : Forces 13 101 11 [1,0,6,0,8,4,9,10,7,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120461 : Forces 13 101 11 [1,0,6,0,8,4,9,0,7,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65481 : Forces 13 101 10 [1,0,6,0,8,4,9,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step120457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120458⟩, True.intro⟩, step120459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120460⟩, True.intro⟩, step120461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120462 : Forces 13 101 11 [1,0,6,0,8,4,0,9,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step120463 : Forces 13 101 11 [1,10,6,0,8,4,0,9,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step120464 : Forces 13 101 11 [1,0,6,10,8,4,0,9,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step120465 : Forces 13 101 11 [1,0,6,0,8,4,10,9,7,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120466 : Forces 13 101 11 [1,0,6,0,8,4,0,9,7,10,2,3] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step65482 : Forces 13 101 10 [1,0,6,0,8,4,0,9,7,0,2,3] [] Required := by
  refine splitGap ?_ step120462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120463⟩, True.intro⟩, step120464⟩, True.intro⟩, True.intro⟩, step120465⟩, True.intro⟩, True.intro⟩, step120466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65483 : Forces 13 101 10 [1,0,6,0,8,4,0,0,7,9,2,3] [] Required := by
  refine priced 10 [(2,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step30907 : Forces 13 101 9 [1,0,6,0,8,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65479⟩, True.intro⟩, step65480⟩, True.intro⟩, True.intro⟩, step65481⟩, step65482⟩, True.intro⟩, step65483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65484 : Forces 13 101 10 [1,0,6,0,0,4,8,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step191777 : Forces 13 101 12 [1,9,6,0,0,4,8,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step191778 : Forces 13 101 12 [1,9,6,11,0,4,8,0,7,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step191779 : Forces 13 101 12 [1,9,6,0,11,4,8,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step363531 : Forces 13 101 14 [1,9,6,0,0,4,8,11,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step363532 : Forces 13 101 14 [1,9,6,13,0,4,8,11,7,0,2,3] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step411390 : Forces 13 101 15 [1,9,6,0,13,4,8,11,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411391 : Forces 13 101 15 [1,9,6,14,13,4,8,11,7,0,2,3] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step411392 : Forces 13 101 15 [1,9,6,0,13,4,8,11,7,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step363533 : Forces 13 101 14 [1,9,6,0,13,4,8,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step411390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363534 : Forces 13 101 14 [1,9,6,0,0,4,8,11,7,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step279779 : Forces 13 101 13 [1,9,6,0,0,4,8,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step363531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363532⟩, step363533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step191780 : Forces 13 101 12 [1,9,6,0,0,4,8,11,7,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279779
  decide +kernel

theorem step191781 : Forces 13 101 12 [1,9,6,0,0,4,8,0,7,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120467 : Forces 13 101 11 [1,9,6,0,0,4,8,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step191777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step191778⟩, step191779⟩, True.intro⟩, True.intro⟩, step191780⟩, True.intro⟩, step191781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65485 : Forces 13 101 10 [1,9,6,0,0,4,8,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120467
  decide +kernel

theorem step65486 : Forces 13 101 10 [1,0,6,9,0,4,8,0,7,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step120468 : Forces 13 101 11 [1,0,6,0,9,4,8,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step411393 : Forces 13 101 15 [1,10,6,0,9,4,8,0,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411394 : Forces 13 101 15 [1,10,6,14,9,4,8,0,7,0,2,3] [] Required := by
  refine priced 20 [(2,p 0x64c524a928389418420a),(1,p 0x3262924c841c420c)] ?_
  decide +kernel

theorem step411395 : Forces 13 101 15 [1,10,6,0,9,4,8,14,7,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step411396 : Forces 13 101 15 [1,10,6,0,9,4,8,0,7,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step363535 : Forces 13 101 14 [1,10,6,0,9,4,8,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step411393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411395⟩, True.intro⟩, step411396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step279780 : Forces 13 101 13 [1,10,6,0,9,4,8,0,7,0,2,3] [] Required := by
  refine advance 4 6 ?_ step363535
  decide +kernel

theorem step191782 : Forces 13 101 12 [1,10,6,0,9,4,8,0,7,0,2,3] [] Required := by
  refine advance 5 7 ?_ step279780
  decide +kernel

theorem step120469 : Forces 13 101 11 [1,10,6,0,9,4,8,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step191782
  decide +kernel

theorem step120470 : Forces 13 101 11 [1,0,6,10,9,4,8,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step120471 : Forces 13 101 11 [1,0,6,0,9,4,8,10,7,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120472 : Forces 13 101 11 [1,0,6,0,9,4,8,0,7,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65487 : Forces 13 101 10 [1,0,6,0,9,4,8,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step120468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120469⟩, True.intro⟩, step120470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120471⟩, True.intro⟩, step120472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120473 : Forces 13 101 11 [1,0,6,0,0,4,8,9,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step120474 : Forces 13 101 11 [1,10,6,0,0,4,8,9,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step120475 : Forces 13 101 11 [1,0,6,10,0,4,8,9,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step120476 : Forces 13 101 11 [1,0,6,0,10,4,8,9,7,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120477 : Forces 13 101 11 [1,0,6,0,0,4,8,9,7,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step65488 : Forces 13 101 10 [1,0,6,0,0,4,8,9,7,0,2,3] [] Required := by
  refine splitGap ?_ step120473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120474⟩, True.intro⟩, step120475⟩, step120476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65489 : Forces 13 101 10 [1,0,6,0,0,4,8,0,7,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step30908 : Forces 13 101 9 [1,0,6,0,0,4,8,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step65484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65485⟩, True.intro⟩, step65486⟩, step65487⟩, True.intro⟩, True.intro⟩, step65488⟩, True.intro⟩, step65489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65490 : Forces 13 101 10 [1,0,6,0,0,4,0,8,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step65491 : Forces 13 101 10 [1,9,6,0,0,4,0,8,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step65492 : Forces 13 101 10 [1,0,6,9,0,4,0,8,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step120478 : Forces 13 101 11 [1,0,6,0,9,4,0,8,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step279781 : Forces 13 101 13 [1,10,6,0,9,4,0,8,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step279782 : Forces 13 101 13 [1,10,6,12,9,4,0,8,7,0,2,3] [] Required := by
  refine priced 41 [(3,p 0xc98a48c520992730939439c8),(1,p 0xc98a48c520992730839439c8),(1,p 0x192d491e39cc)] ?_
  decide +kernel

theorem step279783 : Forces 13 101 13 [1,10,6,0,9,4,12,8,7,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step279784 : Forces 13 101 13 [1,10,6,0,9,4,0,8,7,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step191783 : Forces 13 101 12 [1,10,6,0,9,4,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step279781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step279782⟩, True.intro⟩, True.intro⟩, step279783⟩, True.intro⟩, True.intro⟩, step279784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120479 : Forces 13 101 11 [1,10,6,0,9,4,0,8,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step191783
  decide +kernel

theorem step120480 : Forces 13 101 11 [1,0,6,10,9,4,0,8,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step120481 : Forces 13 101 11 [1,0,6,0,9,4,10,8,7,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120482 : Forces 13 101 11 [1,0,6,0,9,4,0,8,7,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step65493 : Forces 13 101 10 [1,0,6,0,9,4,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step120478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120479⟩, True.intro⟩, step120480⟩, True.intro⟩, True.intro⟩, step120481⟩, True.intro⟩, True.intro⟩, step120482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120483 : Forces 13 101 11 [1,0,6,0,0,4,9,8,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step120484 : Forces 13 101 11 [1,10,6,0,0,4,9,8,7,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step120485 : Forces 13 101 11 [1,0,6,10,0,4,9,8,7,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step120486 : Forces 13 101 11 [1,0,6,0,10,4,9,8,7,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step120487 : Forces 13 101 11 [1,0,6,0,0,4,9,8,7,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step65494 : Forces 13 101 10 [1,0,6,0,0,4,9,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step120483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120484⟩, True.intro⟩, step120485⟩, step120486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65495 : Forces 13 101 10 [1,0,6,0,0,4,0,8,7,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step30909 : Forces 13 101 9 [1,0,6,0,0,4,0,8,7,0,2,3] [] Required := by
  refine splitGap ?_ step65490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65491⟩, True.intro⟩, step65492⟩, step65493⟩, True.intro⟩, step65494⟩, True.intro⟩, True.intro⟩, step65495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30910 : Forces 13 101 9 [1,0,6,0,0,4,0,0,7,8,2,3] [] Required := by
  refine priced 10000 [(102,p 0xcae49cc44f1c83122082),(306,p 0xca641cc3cd1883122082),(408,p 0x9a641cc3cd1483122082),(102,p 0x9a641cc3cd1083122082),(102,p 0x9a241cc3cd10830e1882),(307,p 0x9a241cc34d10830e1882),(714,p 0x2688e730d14840e1882)] ?_
  decide +kernel

theorem step14110 : Forces 13 101 8 [1,0,6,0,0,4,0,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step30904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30905⟩, True.intro⟩, step30906⟩, step30907⟩, True.intro⟩, step30908⟩, step30909⟩, True.intro⟩, step30910⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
