import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31415 : Forces 13 101 9 [1,0,7,0,6,0,0,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step121922 : Forces 13 101 11 [1,8,7,0,6,0,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step121923 : Forces 13 101 11 [1,8,7,10,6,0,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step121924 : Forces 13 101 11 [1,8,7,0,6,10,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step194609 : Forces 13 101 12 [1,8,7,0,6,0,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step283393 : Forces 13 101 13 [1,8,7,11,6,0,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step283394 : Forces 13 101 13 [1,8,7,11,6,12,10,4,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step283395 : Forces 13 101 13 [1,8,7,11,6,0,10,4,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step283396 : Forces 13 101 13 [1,8,7,11,6,0,10,4,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step194610 : Forces 13 101 12 [1,8,7,11,6,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283394⟩, True.intro⟩, True.intro⟩, step283395⟩, step283396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283397 : Forces 13 101 13 [1,8,7,0,6,11,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step283398 : Forces 13 101 13 [1,8,7,12,6,11,10,4,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step283399 : Forces 13 101 13 [1,8,7,0,6,11,10,4,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step283400 : Forces 13 101 13 [1,8,7,0,6,11,10,4,0,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194611 : Forces 13 101 12 [1,8,7,0,6,11,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283399⟩, step283400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194612 : Forces 13 101 12 [1,8,7,0,6,0,10,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step194613 : Forces 13 101 12 [1,8,7,0,6,0,10,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121925 : Forces 13 101 11 [1,8,7,0,6,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194610⟩, True.intro⟩, step194611⟩, True.intro⟩, True.intro⟩, step194612⟩, step194613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194614 : Forces 13 101 12 [1,8,7,0,6,0,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step194615 : Forces 13 101 12 [1,8,7,11,6,0,0,4,10,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0x32629231482699062873103186),(370,p 0x19314918a4134483143188)] ?_
  decide +kernel

theorem step283401 : Forces 13 101 13 [1,8,7,0,6,11,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step283402 : Forces 13 101 13 [1,8,7,12,6,11,0,4,10,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step283403 : Forces 13 101 13 [1,8,7,0,6,11,12,4,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step283404 : Forces 13 101 13 [1,8,7,0,6,11,0,4,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194616 : Forces 13 101 12 [1,8,7,0,6,11,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283402⟩, True.intro⟩, True.intro⟩, step283403⟩, True.intro⟩, True.intro⟩, step283404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194617 : Forces 13 101 12 [1,8,7,0,6,0,11,4,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step194618 : Forces 13 101 12 [1,8,7,0,6,0,0,4,10,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121926 : Forces 13 101 11 [1,8,7,0,6,0,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194615⟩, True.intro⟩, step194616⟩, step194617⟩, True.intro⟩, True.intro⟩, step194618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121927 : Forces 13 101 11 [1,8,7,0,6,0,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66554 : Forces 13 101 10 [1,8,7,0,6,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121923⟩, True.intro⟩, step121924⟩, step121925⟩, True.intro⟩, step121926⟩, step121927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31416 : Forces 13 101 9 [1,8,7,0,6,0,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66554
  decide +kernel

theorem step31417 : Forces 13 101 9 [1,0,7,8,6,0,0,4,0,0,2,3] [] Required := by
  refine priced 10002 [(175,p 0x32c989413448314398818c3162882),(878,p 0x32c989413448314318818c3162882),(175,p 0x329929413448314318818c3162882)] ?_
  decide +kernel

theorem step66555 : Forces 13 101 10 [1,0,7,0,6,8,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step194619 : Forces 13 101 12 [1,9,7,0,6,8,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step194620 : Forces 13 101 12 [1,9,7,11,6,8,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step283405 : Forces 13 101 13 [1,9,7,0,6,8,11,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step283406 : Forces 13 101 13 [1,9,7,12,6,8,11,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step283407 : Forces 13 101 13 [1,9,7,0,6,8,11,4,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step283408 : Forces 13 101 13 [1,9,7,0,6,8,11,4,0,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194621 : Forces 13 101 12 [1,9,7,0,6,8,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283407⟩, step283408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283409 : Forces 13 101 13 [1,9,7,0,6,8,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step283410 : Forces 13 101 13 [1,9,7,12,6,8,0,4,11,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step283411 : Forces 13 101 13 [1,9,7,0,6,8,12,4,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step283412 : Forces 13 101 13 [1,9,7,0,6,8,0,4,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194622 : Forces 13 101 12 [1,9,7,0,6,8,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283410⟩, True.intro⟩, True.intro⟩, step283411⟩, True.intro⟩, True.intro⟩, step283412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194623 : Forces 13 101 12 [1,9,7,0,6,8,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121928 : Forces 13 101 11 [1,9,7,0,6,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194620⟩, True.intro⟩, True.intro⟩, step194621⟩, True.intro⟩, step194622⟩, step194623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66556 : Forces 13 101 10 [1,9,7,0,6,8,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121928
  decide +kernel

theorem step66557 : Forces 13 101 10 [1,0,7,9,6,8,0,4,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step66558 : Forces 13 101 10 [1,0,7,0,6,8,9,4,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step66559 : Forces 13 101 10 [1,0,7,0,6,8,0,4,9,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x19314918a41324e612728f1883162882),(371,p 0x19314918a41324e612728d1883122082),(370,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step66560 : Forces 13 101 10 [1,0,7,0,6,8,0,4,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step31418 : Forces 13 101 9 [1,0,7,0,6,8,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66556⟩, True.intro⟩, step66557⟩, True.intro⟩, True.intro⟩, step66558⟩, True.intro⟩, step66559⟩, step66560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66561 : Forces 13 101 10 [1,0,7,0,6,0,8,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step194624 : Forces 13 101 12 [1,9,7,0,6,0,8,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step194625 : Forces 13 101 12 [1,9,7,11,6,0,8,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step194626 : Forces 13 101 12 [1,9,7,0,6,11,8,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step365835 : Forces 13 101 14 [1,9,7,0,6,0,8,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step412600 : Forces 13 101 15 [1,9,7,13,6,0,8,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412601 : Forces 13 101 15 [1,9,7,13,6,14,8,4,11,0,2,3] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step412602 : Forces 13 101 15 [1,9,7,13,6,0,8,4,11,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step365836 : Forces 13 101 14 [1,9,7,13,6,0,8,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412603 : Forces 13 101 15 [1,9,7,0,6,13,8,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412604 : Forces 13 101 15 [1,9,7,14,6,13,8,4,11,0,2,3] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step412605 : Forces 13 101 15 [1,9,7,0,6,13,8,4,11,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365837 : Forces 13 101 14 [1,9,7,0,6,13,8,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365838 : Forces 13 101 14 [1,9,7,0,6,0,8,4,11,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step283413 : Forces 13 101 13 [1,9,7,0,6,0,8,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365836⟩, True.intro⟩, step365837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194627 : Forces 13 101 12 [1,9,7,0,6,0,8,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step283413
  decide +kernel

theorem step194628 : Forces 13 101 12 [1,9,7,0,6,0,8,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121929 : Forces 13 101 11 [1,9,7,0,6,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194625⟩, True.intro⟩, step194626⟩, True.intro⟩, True.intro⟩, step194627⟩, step194628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66562 : Forces 13 101 10 [1,9,7,0,6,0,8,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121929
  decide +kernel

theorem step66563 : Forces 13 101 10 [1,0,7,9,6,0,8,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a04a4e448314398818c3162882)] ?_
  decide +kernel

theorem step66564 : Forces 13 101 10 [1,0,7,0,6,9,8,4,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step66565 : Forces 13 101 10 [1,0,7,0,6,0,8,4,9,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step121930 : Forces 13 101 11 [1,0,7,0,6,0,8,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step121931 : Forces 13 101 11 [1,10,7,0,6,0,8,4,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step121932 : Forces 13 101 11 [1,0,7,10,6,0,8,4,0,9,2,3] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c8314398818c3162882),(715,p 0x4a521cc60a1082),(1428,p 0x18c60a1082)] ?_
  decide +kernel

theorem step121933 : Forces 13 101 11 [1,0,7,0,6,10,8,4,0,9,2,3] [] Required := by
  refine priced 10000 [(357,p 0x64c4a0624e25261292911c83162882),(1429,p 0xa92940b10830e1882),(357,p 0x992940b10830e1882)] ?_
  decide +kernel

theorem step121934 : Forces 13 101 11 [1,0,7,0,6,0,8,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66566 : Forces 13 101 10 [1,0,7,0,6,0,8,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step121930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121931⟩, True.intro⟩, step121932⟩, True.intro⟩, step121933⟩, True.intro⟩, True.intro⟩, step121934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31419 : Forces 13 101 9 [1,0,7,0,6,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66562⟩, True.intro⟩, step66563⟩, True.intro⟩, step66564⟩, True.intro⟩, True.intro⟩, step66565⟩, step66566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31420 : Forces 13 101 9 [1,0,7,0,6,0,0,4,8,0,2,3] [] Required := by
  refine priced 51 [(1,p 0x32629231482e992628f1883162882),(2,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882),(1,p 0x326292314826990628d1883162882),(1,p 0x18c60a1082)] ?_
  decide +kernel

theorem step66567 : Forces 13 101 10 [1,0,7,0,6,0,0,4,0,8,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step66568 : Forces 13 101 10 [1,9,7,0,6,0,0,4,0,8,2,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step66569 : Forces 13 101 10 [1,0,7,9,6,0,0,4,0,8,2,3] [] Required := by
  refine priced 20 [(2,p 0xc989413448314318818c3162882),(1,p 0x264a5044f18c50e1882),(1,p 0x318c)] ?_
  decide +kernel

theorem step194629 : Forces 13 101 12 [1,0,7,0,6,9,0,4,0,8,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step412606 : Forces 13 101 15 [1,11,7,0,6,9,0,4,0,8,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step412607 : Forces 13 101 15 [1,11,7,14,6,9,0,4,0,8,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c8),(1,p 0x39ce)] ?_
  decide +kernel

theorem step412608 : Forces 13 101 15 [1,11,7,0,6,9,14,4,0,8,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step412609 : Forces 13 101 15 [1,11,7,0,6,9,0,4,14,8,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step365839 : Forces 13 101 14 [1,11,7,0,6,9,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step412606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412607⟩, True.intro⟩, True.intro⟩, step412608⟩, True.intro⟩, step412609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283414 : Forces 13 101 13 [1,11,7,0,6,9,0,4,0,8,2,3] [] Required := by
  refine advance 9 12 ?_ step365839
  decide +kernel

theorem step194630 : Forces 13 101 12 [1,11,7,0,6,9,0,4,0,8,2,3] [] Required := by
  refine advance 0 2 ?_ step283414
  decide +kernel

theorem step194631 : Forces 13 101 12 [1,0,7,11,6,9,0,4,0,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc20e5122082),(1,p 0x1294911ce60e1882)] ?_
  decide +kernel

theorem step194632 : Forces 13 101 12 [1,0,7,0,6,9,11,4,0,8,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step194633 : Forces 13 101 12 [1,0,7,0,6,9,0,4,11,8,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step121935 : Forces 13 101 11 [1,0,7,0,6,9,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step194629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step194630⟩, True.intro⟩, step194631⟩, True.intro⟩, True.intro⟩, step194632⟩, True.intro⟩, step194633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66570 : Forces 13 101 10 [1,0,7,0,6,9,0,4,0,8,2,3] [] Required := by
  refine advance 9 11 ?_ step121935
  decide +kernel

theorem step66571 : Forces 13 101 10 [1,0,7,0,6,0,9,4,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step66572 : Forces 13 101 10 [1,0,7,0,6,0,0,4,9,8,2,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step31421 : Forces 13 101 9 [1,0,7,0,6,0,0,4,0,8,2,3] [] Required := by
  refine splitGap ?_ step66567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66568⟩, True.intro⟩, step66569⟩, True.intro⟩, step66570⟩, step66571⟩, True.intro⟩, step66572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14236 : Forces 13 101 8 [1,0,7,0,6,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31416⟩, True.intro⟩, step31417⟩, True.intro⟩, step31418⟩, step31419⟩, True.intro⟩, step31420⟩, step31421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31422 : Forces 13 101 9 [1,0,0,7,6,0,0,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282699062873105962882),(1,p 0x65925282688e62863104922082),(1,p 0x3299294113c631438e1882)] ?_
  decide +kernel

theorem step121936 : Forces 13 101 11 [1,8,0,7,6,0,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step121937 : Forces 13 101 11 [1,8,10,7,6,0,0,4,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x6592d282689062873103186),(1,p 0x32c9694134483143188)] ?_
  decide +kernel

theorem step121938 : Forces 13 101 11 [1,8,0,7,6,10,0,4,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0a92730839441c834518828c2),(1,p 0x1964c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step194634 : Forces 13 101 12 [1,8,0,7,6,0,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step194635 : Forces 13 101 12 [1,8,11,7,6,0,10,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32c98940949c89062873103186)] ?_
  decide +kernel

theorem step194636 : Forces 13 101 12 [1,8,0,7,6,11,10,4,0,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x32c98940949c4a4c34518828c2),(477,p 0x6494a418c6)] ?_
  decide +kernel

theorem step194637 : Forces 13 101 12 [1,8,0,7,6,0,10,4,11,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step194638 : Forces 13 101 12 [1,8,0,7,6,0,10,4,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step121939 : Forces 13 101 11 [1,8,0,7,6,0,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194635⟩, True.intro⟩, True.intro⟩, step194636⟩, True.intro⟩, True.intro⟩, step194637⟩, step194638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121940 : Forces 13 101 11 [1,8,0,7,6,0,0,4,10,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step194639 : Forces 13 101 12 [1,8,0,7,6,0,0,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step194640 : Forces 13 101 12 [1,8,11,7,6,0,0,4,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x1931282689062873103186)] ?_
  decide +kernel

theorem step194641 : Forces 13 101 12 [1,8,0,7,6,11,0,4,0,10,2,3] [] Required := by
  refine priced 11 [(1,p 0x64c4a0990730839441c834518828c2),(1,p 0x992940839c18c6)] ?_
  decide +kernel

theorem step194642 : Forces 13 101 12 [1,8,0,7,6,0,11,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step194643 : Forces 13 101 12 [1,8,0,7,6,0,0,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step121941 : Forces 13 101 11 [1,8,0,7,6,0,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step194639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194640⟩, True.intro⟩, True.intro⟩, step194641⟩, step194642⟩, True.intro⟩, step194643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66573 : Forces 13 101 10 [1,8,0,7,6,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121937⟩, True.intro⟩, True.intro⟩, step121938⟩, step121939⟩, True.intro⟩, step121940⟩, step121941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31423 : Forces 13 101 9 [1,8,0,7,6,0,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66573
  decide +kernel

theorem step31424 : Forces 13 101 9 [1,0,8,7,6,0,0,4,0,0,2,3] [] Required := by
  refine priced 10002 [(175,p 0x32c989413448314398818c3162882),(878,p 0x32c989413448314318818c3162882),(175,p 0x329929413448314318818c3162882)] ?_
  decide +kernel

theorem step31425 : Forces 13 101 9 [1,0,0,7,6,8,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(333,p 0x32c98941724e61072883906962882),(667,p 0x32c98941320e61072883906962882),(167,p 0x2d4a0a1082)] ?_
  decide +kernel

theorem step31426 : Forces 13 101 9 [1,0,0,7,6,0,8,4,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step31427 : Forces 13 101 9 [1,0,0,7,6,0,0,4,8,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482699062873105962882)] ?_
  decide +kernel

theorem step31428 : Forces 13 101 9 [1,0,0,7,6,0,0,4,0,8,2,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step14237 : Forces 13 101 8 [1,0,0,7,6,0,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31423⟩, step31424⟩, True.intro⟩, True.intro⟩, step31425⟩, step31426⟩, True.intro⟩, step31427⟩, step31428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31429 : Forces 13 101 9 [1,0,0,0,6,7,0,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step121942 : Forces 13 101 11 [1,8,0,0,6,7,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step194644 : Forces 13 101 12 [1,8,10,0,6,7,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step194645 : Forces 13 101 12 [1,8,10,11,6,7,0,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a0990730839441c8)] ?_
  decide +kernel

theorem step194646 : Forces 13 101 12 [1,8,10,0,6,7,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step283415 : Forces 13 101 13 [1,8,10,0,6,7,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step283416 : Forces 13 101 13 [1,8,10,12,6,7,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step283417 : Forces 13 101 13 [1,8,10,0,6,7,12,4,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step283418 : Forces 13 101 13 [1,8,10,0,6,7,0,4,11,12,2,3] [] Required := by
  refine priced 7 [(1,p 0x990730839468a41842082102)] ?_
  decide +kernel

theorem step194647 : Forces 13 101 12 [1,8,10,0,6,7,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283416⟩, True.intro⟩, True.intro⟩, step283417⟩, True.intro⟩, True.intro⟩, step283418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194648 : Forces 13 101 12 [1,8,10,0,6,7,0,4,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step121943 : Forces 13 101 11 [1,8,10,0,6,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194645⟩, True.intro⟩, True.intro⟩, step194646⟩, True.intro⟩, step194647⟩, step194648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194649 : Forces 13 101 12 [1,8,0,10,6,7,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step194650 : Forces 13 101 12 [1,8,11,10,6,7,0,4,0,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1964c4a0990730839441c8)] ?_
  decide +kernel

theorem step194651 : Forces 13 101 12 [1,8,0,10,6,7,11,4,0,0,2,3] [] Required := by
  refine priced 9999 [(952,p 0x32c98940949c4a4c34518828c2),(477,p 0x6494a418c6)] ?_
  decide +kernel

theorem step194652 : Forces 13 101 12 [1,8,0,10,6,7,0,4,11,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c834518828c2),(638,p 0xc98a48c520992730839439c834518828c2),(213,p 0x64c52462904c839841ca2c418820c2)] ?_
  decide +kernel

theorem step194653 : Forces 13 101 12 [1,8,0,10,6,7,0,4,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121944 : Forces 13 101 11 [1,8,0,10,6,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194651⟩, True.intro⟩, step194652⟩, step194653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194654 : Forces 13 101 12 [1,8,0,0,6,7,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step283419 : Forces 13 101 13 [1,8,11,0,6,7,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step283420 : Forces 13 101 13 [1,8,11,12,6,7,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step436019 : Forces 13 101 16 [1,8,11,0,6,7,10,4,12,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step436020 : Forces 13 101 16 [1,8,11,15,6,7,10,4,12,0,2,3] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step436021 : Forces 13 101 16 [1,8,11,0,6,7,10,4,12,15,2,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step412610 : Forces 13 101 15 [1,8,11,0,6,7,10,4,12,0,2,3] [] Required := by
  refine splitGap ?_ step436019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step436020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365840 : Forces 13 101 14 [1,8,11,0,6,7,10,4,12,0,2,3] [] Required := by
  refine advance 6 8 ?_ step412610
  decide +kernel

theorem step283421 : Forces 13 101 13 [1,8,11,0,6,7,10,4,12,0,2,3] [] Required := by
  refine advance 4 6 ?_ step365840
  decide +kernel

theorem step283422 : Forces 13 101 13 [1,8,11,0,6,7,10,4,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194655 : Forces 13 101 12 [1,8,11,0,6,7,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283421⟩, step283422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194656 : Forces 13 101 12 [1,8,0,11,6,7,10,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step194657 : Forces 13 101 12 [1,8,0,0,6,7,10,4,11,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x326292314818a39134518828c2)] ?_
  decide +kernel

theorem step194658 : Forces 13 101 12 [1,8,0,0,6,7,10,4,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step121945 : Forces 13 101 11 [1,8,0,0,6,7,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194655⟩, step194656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194657⟩, step194658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194659 : Forces 13 101 12 [1,8,0,0,6,7,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step283423 : Forces 13 101 13 [1,8,11,0,6,7,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step283424 : Forces 13 101 13 [1,8,11,12,6,7,0,4,10,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step283425 : Forces 13 101 13 [1,8,11,0,6,7,12,4,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step283426 : Forces 13 101 13 [1,8,11,0,6,7,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194660 : Forces 13 101 12 [1,8,11,0,6,7,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283424⟩, True.intro⟩, True.intro⟩, step283425⟩, True.intro⟩, True.intro⟩, step283426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194661 : Forces 13 101 12 [1,8,0,11,6,7,0,4,10,0,2,3] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c834518828c2),(638,p 0xc98a48c520992730839439c834518828c2),(213,p 0x64c52462904c839841ca2c418820c2)] ?_
  decide +kernel

theorem step194662 : Forces 13 101 12 [1,8,0,0,6,7,11,4,10,0,2,3] [] Required := by
  refine priced 12 [(1,p 0x326292314818a39134518828c2)] ?_
  decide +kernel

theorem step194663 : Forces 13 101 12 [1,8,0,0,6,7,0,4,10,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step121946 : Forces 13 101 11 [1,8,0,0,6,7,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194660⟩, step194661⟩, True.intro⟩, True.intro⟩, step194662⟩, True.intro⟩, True.intro⟩, step194663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194664 : Forces 13 101 12 [1,8,0,0,6,7,0,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step412611 : Forces 13 101 15 [1,8,11,0,6,7,0,4,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step412612 : Forces 13 101 15 [1,8,11,14,6,7,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step445784 : Forces 13 101 17 [1,8,11,0,6,7,14,4,0,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step445785 : Forces 13 101 17 [1,8,11,16,6,7,14,4,0,10,2,3] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step445786 : Forces 13 101 17 [1,8,11,0,6,7,14,4,16,10,2,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step436022 : Forces 13 101 16 [1,8,11,0,6,7,14,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step445784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412613 : Forces 13 101 15 [1,8,11,0,6,7,14,4,0,10,2,3] [] Required := by
  refine advance 9 12 ?_ step436022
  decide +kernel

theorem step445787 : Forces 13 101 17 [1,8,11,0,6,7,0,4,14,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step445788 : Forces 13 101 17 [1,8,11,16,6,7,0,4,14,10,2,3] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step445789 : Forces 13 101 17 [1,8,11,0,6,7,16,4,14,10,2,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step436023 : Forces 13 101 16 [1,8,11,0,6,7,0,4,14,10,2,3] [] Required := by
  refine splitGap ?_ step445787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445788⟩, True.intro⟩, True.intro⟩, step445789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412614 : Forces 13 101 15 [1,8,11,0,6,7,0,4,14,10,2,3] [] Required := by
  refine advance 9 12 ?_ step436023
  decide +kernel

theorem step365841 : Forces 13 101 14 [1,8,11,0,6,7,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step412611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412612⟩, True.intro⟩, True.intro⟩, step412613⟩, True.intro⟩, step412614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283427 : Forces 13 101 13 [1,8,11,0,6,7,0,4,0,10,2,3] [] Required := by
  refine advance 4 6 ?_ step365841
  decide +kernel

theorem step194665 : Forces 13 101 12 [1,8,11,0,6,7,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283427
  decide +kernel

theorem step412615 : Forces 13 101 15 [1,8,0,11,6,7,0,4,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step445790 : Forces 13 101 17 [1,8,14,11,6,7,0,4,0,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445791 : Forces 13 101 17 [1,8,14,11,6,7,16,4,0,10,2,3] [] Required := by
  refine collision 0 3 5 7 23 ?_
  decide +kernel

theorem step445792 : Forces 13 101 17 [1,8,14,11,6,7,0,4,16,10,2,3] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step436024 : Forces 13 101 16 [1,8,14,11,6,7,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step445790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445791⟩, True.intro⟩, step445792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412616 : Forces 13 101 15 [1,8,14,11,6,7,0,4,0,10,2,3] [] Required := by
  refine advance 9 12 ?_ step436024
  decide +kernel

theorem step412617 : Forces 13 101 15 [1,8,0,11,6,7,14,4,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step412618 : Forces 13 101 15 [1,8,0,11,6,7,0,4,14,10,2,3] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step365842 : Forces 13 101 14 [1,8,0,11,6,7,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step412615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412617⟩, True.intro⟩, step412618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283428 : Forces 13 101 13 [1,8,0,11,6,7,0,4,0,10,2,3] [] Required := by
  refine advance 4 6 ?_ step365842
  decide +kernel

theorem step194666 : Forces 13 101 12 [1,8,0,11,6,7,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283428
  decide +kernel

theorem step194667 : Forces 13 101 12 [1,8,0,0,6,7,11,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step194668 : Forces 13 101 12 [1,8,0,0,6,7,0,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step121947 : Forces 13 101 11 [1,8,0,0,6,7,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step194664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194665⟩, step194666⟩, True.intro⟩, True.intro⟩, step194667⟩, True.intro⟩, step194668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66574 : Forces 13 101 10 [1,8,0,0,6,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121943⟩, step121944⟩, True.intro⟩, True.intro⟩, step121945⟩, True.intro⟩, step121946⟩, step121947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31430 : Forces 13 101 9 [1,8,0,0,6,7,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66574
  decide +kernel

theorem step66575 : Forces 13 101 10 [1,0,8,0,6,7,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step194669 : Forces 13 101 12 [1,9,8,0,6,7,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step194670 : Forces 13 101 12 [1,9,8,11,6,7,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step194671 : Forces 13 101 12 [1,9,8,0,6,7,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step283429 : Forces 13 101 13 [1,9,8,0,6,7,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step283430 : Forces 13 101 13 [1,9,8,12,6,7,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step412619 : Forces 13 101 15 [1,9,8,0,6,7,12,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412620 : Forces 13 101 15 [1,9,8,14,6,7,12,4,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step412621 : Forces 13 101 15 [1,9,8,0,6,7,12,4,11,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step365843 : Forces 13 101 14 [1,9,8,0,6,7,12,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283431 : Forces 13 101 13 [1,9,8,0,6,7,12,4,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step365843
  decide +kernel

theorem step283432 : Forces 13 101 13 [1,9,8,0,6,7,0,4,11,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194672 : Forces 13 101 12 [1,9,8,0,6,7,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283430⟩, True.intro⟩, True.intro⟩, step283431⟩, True.intro⟩, True.intro⟩, step283432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194673 : Forces 13 101 12 [1,9,8,0,6,7,0,4,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step121948 : Forces 13 101 11 [1,9,8,0,6,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194670⟩, True.intro⟩, True.intro⟩, step194671⟩, True.intro⟩, step194672⟩, step194673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66576 : Forces 13 101 10 [1,9,8,0,6,7,0,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121948
  decide +kernel

theorem step66577 : Forces 13 101 10 [1,0,8,9,6,7,0,4,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step66578 : Forces 13 101 10 [1,0,8,0,6,7,9,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step66579 : Forces 13 101 10 [1,0,8,0,6,7,0,4,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step121949 : Forces 13 101 11 [1,0,8,0,6,7,0,4,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step121950 : Forces 13 101 11 [1,10,8,0,6,7,0,4,0,9,2,3] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step121951 : Forces 13 101 11 [1,0,8,10,6,7,0,4,0,9,2,3] [] Required := by
  refine priced 10000 [(556,p 0x3262504c839841ca20e4162882),(555,p 0x3262504c839841ca1ce4122082),(556,p 0x1ce70a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step121952 : Forces 13 101 11 [1,0,8,0,6,7,10,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step121953 : Forces 13 101 11 [1,0,8,0,6,7,0,4,10,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step66580 : Forces 13 101 10 [1,0,8,0,6,7,0,4,0,9,2,3] [] Required := by
  refine splitGap ?_ step121949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121950⟩, True.intro⟩, step121951⟩, True.intro⟩, True.intro⟩, step121952⟩, True.intro⟩, step121953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31431 : Forces 13 101 9 [1,0,8,0,6,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66576⟩, True.intro⟩, step66577⟩, True.intro⟩, True.intro⟩, step66578⟩, True.intro⟩, step66579⟩, step66580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31432 : Forces 13 101 9 [1,0,0,8,6,7,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(333,p 0x32c98941724e61072883906962882),(667,p 0x32c98941320e61072883906962882),(167,p 0x2d4a0a1082)] ?_
  decide +kernel

theorem step31433 : Forces 13 101 9 [1,0,0,0,6,7,8,4,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step31434 : Forces 13 101 9 [1,0,0,0,6,7,0,4,8,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x32629231482649cc24e51e6962882),(278,p 0x32629231482649cc24e51e6922082),(555,p 0x32629231482649cc20e51a6922082),(556,p 0x38a1082)] ?_
  decide +kernel

theorem step31435 : Forces 13 101 9 [1,0,0,0,6,7,0,4,0,8,2,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step14238 : Forces 13 101 8 [1,0,0,0,6,7,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31430⟩, step31431⟩, step31432⟩, True.intro⟩, True.intro⟩, step31433⟩, True.intro⟩, step31434⟩, step31435⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
