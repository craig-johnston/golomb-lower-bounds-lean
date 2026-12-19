import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41887 : Forces 13 101 9 [1,0,4,0,0,6,7,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step41888 : Forces 13 101 9 [1,8,4,0,0,6,7,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step86461 : Forces 13 101 10 [1,0,4,8,0,6,7,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step86462 : Forces 13 101 10 [1,9,4,8,0,6,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step86463 : Forces 13 101 10 [1,0,4,8,9,6,7,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step147846 : Forces 13 101 11 [1,0,4,8,0,6,7,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step147847 : Forces 13 101 11 [1,10,4,8,0,6,7,9,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step147848 : Forces 13 101 11 [1,0,4,8,10,6,7,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step147849 : Forces 13 101 11 [1,0,4,8,0,6,7,9,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step147850 : Forces 13 101 11 [1,0,4,8,0,6,7,9,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step86464 : Forces 13 101 10 [1,0,4,8,0,6,7,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147847⟩, True.intro⟩, True.intro⟩, step147848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147849⟩, step147850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86465 : Forces 13 101 10 [1,0,4,8,0,6,7,0,9,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x1931492a4a0e25061e314818a3122082),(3,p 0x193149264a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830d14a4122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step86466 : Forces 13 101 10 [1,0,4,8,0,6,7,0,0,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step41889 : Forces 13 101 9 [1,0,4,8,0,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86462⟩, True.intro⟩, True.intro⟩, step86463⟩, True.intro⟩, True.intro⟩, step86464⟩, step86465⟩, step86466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86467 : Forces 13 101 10 [1,0,4,0,8,6,7,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step86468 : Forces 13 101 10 [1,9,4,0,8,6,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step86469 : Forces 13 101 10 [1,0,4,9,8,6,7,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step147851 : Forces 13 101 11 [1,0,4,0,8,6,7,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step147852 : Forces 13 101 11 [1,10,4,0,8,6,7,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step147853 : Forces 13 101 11 [1,0,4,10,8,6,7,9,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step225722 : Forces 13 101 12 [1,0,4,0,8,6,7,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225723 : Forces 13 101 12 [1,11,4,0,8,6,7,9,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step225724 : Forces 13 101 12 [1,0,4,11,8,6,7,9,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step225725 : Forces 13 101 12 [1,0,4,0,8,6,7,9,10,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step147854 : Forces 13 101 11 [1,0,4,0,8,6,7,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step225722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225723⟩, True.intro⟩, step225724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147855 : Forces 13 101 11 [1,0,4,0,8,6,7,9,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step86470 : Forces 13 101 10 [1,0,4,0,8,6,7,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147852⟩, True.intro⟩, step147853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147854⟩, step147855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147856 : Forces 13 101 11 [1,0,4,0,8,6,7,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step147857 : Forces 13 101 11 [1,10,4,0,8,6,7,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step147858 : Forces 13 101 11 [1,0,4,10,8,6,7,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step225726 : Forces 13 101 12 [1,0,4,0,8,6,7,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step450810 : Forces 13 101 19 [1,11,4,0,8,6,7,10,9,0,3,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450811 : Forces 13 101 19 [1,11,4,18,8,6,7,10,9,0,3,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step450812 : Forces 13 101 19 [1,11,4,0,8,6,7,10,9,18,3,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step450304 : Forces 13 101 18 [1,11,4,0,8,6,7,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step450810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448357 : Forces 13 101 17 [1,11,4,0,8,6,7,10,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step450304
  decide +kernel

theorem step441508 : Forces 13 101 16 [1,11,4,0,8,6,7,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step448357
  decide +kernel

theorem step424520 : Forces 13 101 15 [1,11,4,0,8,6,7,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step441508
  decide +kernel

theorem step387673 : Forces 13 101 14 [1,11,4,0,8,6,7,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step424520
  decide +kernel

theorem step318787 : Forces 13 101 13 [1,11,4,0,8,6,7,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step387673
  decide +kernel

theorem step225727 : Forces 13 101 12 [1,11,4,0,8,6,7,10,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step318787
  decide +kernel

theorem step225728 : Forces 13 101 12 [1,0,4,11,8,6,7,10,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step225729 : Forces 13 101 12 [1,0,4,0,8,6,7,10,9,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step147859 : Forces 13 101 11 [1,0,4,0,8,6,7,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step225726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225727⟩, True.intro⟩, step225728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147860 : Forces 13 101 11 [1,0,4,0,8,6,7,0,9,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step86471 : Forces 13 101 10 [1,0,4,0,8,6,7,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step147856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147857⟩, True.intro⟩, step147858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147859⟩, True.intro⟩, step147860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86472 : Forces 13 101 10 [1,0,4,0,8,6,7,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step41890 : Forces 13 101 9 [1,0,4,0,8,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86468⟩, True.intro⟩, step86469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86470⟩, step86471⟩, step86472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86473 : Forces 13 101 10 [1,0,4,0,0,6,7,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step86474 : Forces 13 101 10 [1,9,4,0,0,6,7,8,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step86475 : Forces 13 101 10 [1,0,4,9,0,6,7,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step86476 : Forces 13 101 10 [1,0,4,0,9,6,7,8,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step147861 : Forces 13 101 11 [1,0,4,0,0,6,7,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step147862 : Forces 13 101 11 [1,10,4,0,0,6,7,8,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step225730 : Forces 13 101 12 [1,0,4,10,0,6,7,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step225731 : Forces 13 101 12 [1,11,4,10,0,6,7,8,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step225732 : Forces 13 101 12 [1,0,4,10,11,6,7,8,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step225733 : Forces 13 101 12 [1,0,4,10,0,6,7,8,9,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step147863 : Forces 13 101 11 [1,0,4,10,0,6,7,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step225730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225731⟩, True.intro⟩, True.intro⟩, step225732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225734 : Forces 13 101 12 [1,0,4,0,10,6,7,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225735 : Forces 13 101 12 [1,11,4,0,10,6,7,8,9,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step225736 : Forces 13 101 12 [1,0,4,11,10,6,7,8,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step225737 : Forces 13 101 12 [1,0,4,0,10,6,7,8,9,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step147864 : Forces 13 101 11 [1,0,4,0,10,6,7,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step225734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225735⟩, True.intro⟩, step225736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147865 : Forces 13 101 11 [1,0,4,0,0,6,7,8,9,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86477 : Forces 13 101 10 [1,0,4,0,0,6,7,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step147861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147862⟩, True.intro⟩, step147863⟩, step147864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86478 : Forces 13 101 10 [1,0,4,0,0,6,7,8,0,9,3,2] [] Required := by
  refine priced 3335 [(31,p 0xc98940c49c624c4d120831a3082),(216,p 0xc98940a49c4a4c44f1883122082),(432,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step41891 : Forces 13 101 9 [1,0,4,0,0,6,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step86473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86474⟩, True.intro⟩, step86475⟩, step86476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86477⟩, step86478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86479 : Forces 13 101 10 [1,0,4,0,0,6,7,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step86480 : Forces 13 101 10 [1,9,4,0,0,6,7,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step86481 : Forces 13 101 10 [1,0,4,9,0,6,7,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step147866 : Forces 13 101 11 [1,0,4,0,9,6,7,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step147867 : Forces 13 101 11 [1,10,4,0,9,6,7,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step147868 : Forces 13 101 11 [1,0,4,10,9,6,7,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step225738 : Forces 13 101 12 [1,0,4,0,9,6,7,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225739 : Forces 13 101 12 [1,11,4,0,9,6,7,10,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step225740 : Forces 13 101 12 [1,0,4,11,9,6,7,10,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step225741 : Forces 13 101 12 [1,0,4,0,9,6,7,10,8,11,3,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step147869 : Forces 13 101 11 [1,0,4,0,9,6,7,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step225738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225739⟩, True.intro⟩, step225740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147870 : Forces 13 101 11 [1,0,4,0,9,6,7,0,8,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step86482 : Forces 13 101 10 [1,0,4,0,9,6,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step147866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147867⟩, True.intro⟩, step147868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147869⟩, True.intro⟩, step147870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147871 : Forces 13 101 11 [1,0,4,0,0,6,7,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step318788 : Forces 13 101 13 [1,10,4,0,0,6,7,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step318789 : Forces 13 101 13 [1,10,4,12,0,6,7,9,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step318790 : Forces 13 101 13 [1,10,4,0,12,6,7,9,8,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step318791 : Forces 13 101 13 [1,10,4,0,0,6,7,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step225742 : Forces 13 101 12 [1,10,4,0,0,6,7,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step318788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318789⟩, step318790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147872 : Forces 13 101 11 [1,10,4,0,0,6,7,9,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step225742
  decide +kernel

theorem step147873 : Forces 13 101 11 [1,0,4,10,0,6,7,9,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step147874 : Forces 13 101 11 [1,0,4,0,10,6,7,9,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step147875 : Forces 13 101 11 [1,0,4,0,0,6,7,9,8,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step86483 : Forces 13 101 10 [1,0,4,0,0,6,7,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step147871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147872⟩, True.intro⟩, step147873⟩, step147874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86484 : Forces 13 101 10 [1,0,4,0,0,6,7,0,8,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step41892 : Forces 13 101 9 [1,0,4,0,0,6,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step86479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86480⟩, True.intro⟩, step86481⟩, step86482⟩, True.intro⟩, True.intro⟩, step86483⟩, True.intro⟩, step86484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41893 : Forces 13 101 9 [1,0,4,0,0,6,7,0,0,8,3,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step19037 : Forces 13 101 8 [1,0,4,0,0,6,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step41887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41888⟩, True.intro⟩, step41889⟩, step41890⟩, True.intro⟩, True.intro⟩, step41891⟩, step41892⟩, step41893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41894 : Forces 13 101 9 [1,0,4,0,0,6,0,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step147876 : Forces 13 101 11 [1,8,4,0,0,6,0,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step147877 : Forces 13 101 11 [1,8,4,10,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step225743 : Forces 13 101 12 [1,8,4,0,10,6,0,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step225744 : Forces 13 101 12 [1,8,4,11,10,6,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step225745 : Forces 13 101 12 [1,8,4,0,10,6,11,7,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x6532528122106),(1,p 0x152529122106),(1,p 0x4a52)] ?_
  decide +kernel

theorem step424521 : Forces 13 101 15 [1,8,4,0,10,6,0,7,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step424522 : Forces 13 101 15 [1,8,4,14,10,6,0,7,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step441509 : Forces 13 101 16 [1,8,4,0,10,6,14,7,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441510 : Forces 13 101 16 [1,8,4,15,10,6,14,7,11,0,3,2] [] Required := by
  refine collision 0 5 5 9 38 ?_
  decide +kernel

theorem step441511 : Forces 13 101 16 [1,8,4,0,10,6,14,7,11,15,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step424523 : Forces 13 101 15 [1,8,4,0,10,6,14,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step441509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424524 : Forces 13 101 15 [1,8,4,0,10,6,0,7,11,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step387674 : Forces 13 101 14 [1,8,4,0,10,6,0,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step424521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424522⟩, True.intro⟩, True.intro⟩, step424523⟩, True.intro⟩, True.intro⟩, step424524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318792 : Forces 13 101 13 [1,8,4,0,10,6,0,7,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387674
  decide +kernel

theorem step225746 : Forces 13 101 12 [1,8,4,0,10,6,0,7,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318792
  decide +kernel

theorem step225747 : Forces 13 101 12 [1,8,4,0,10,6,0,7,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step147878 : Forces 13 101 11 [1,8,4,0,10,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step225743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225744⟩, True.intro⟩, True.intro⟩, step225745⟩, True.intro⟩, step225746⟩, step225747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147879 : Forces 13 101 11 [1,8,4,0,0,6,10,7,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a06922106),(1667,p 0x94a45922106),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step225748 : Forces 13 101 12 [1,8,4,0,0,6,0,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step424525 : Forces 13 101 15 [1,8,4,11,0,6,0,7,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step448358 : Forces 13 101 17 [1,8,4,11,14,6,0,7,10,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448359 : Forces 13 101 17 [1,8,4,11,14,6,16,7,10,0,3,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step448360 : Forces 13 101 17 [1,8,4,11,14,6,0,7,10,16,3,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step441512 : Forces 13 101 16 [1,8,4,11,14,6,0,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step448358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448359⟩, True.intro⟩, True.intro⟩, step448360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424526 : Forces 13 101 15 [1,8,4,11,14,6,0,7,10,0,3,2] [] Required := by
  refine advance 2 4 ?_ step441512
  decide +kernel

theorem step448361 : Forces 13 101 17 [1,8,4,11,0,6,14,7,10,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step448362 : Forces 13 101 17 [1,8,4,11,16,6,14,7,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step448363 : Forces 13 101 17 [1,8,4,11,0,6,14,7,10,16,3,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step441513 : Forces 13 101 16 [1,8,4,11,0,6,14,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step448361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424527 : Forces 13 101 15 [1,8,4,11,0,6,14,7,10,0,3,2] [] Required := by
  refine advance 2 4 ?_ step441513
  decide +kernel

theorem step424528 : Forces 13 101 15 [1,8,4,11,0,6,0,7,10,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step387675 : Forces 13 101 14 [1,8,4,11,0,6,0,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step424525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424526⟩, True.intro⟩, step424527⟩, True.intro⟩, True.intro⟩, step424528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318793 : Forces 13 101 13 [1,8,4,11,0,6,0,7,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387675
  decide +kernel

theorem step225749 : Forces 13 101 12 [1,8,4,11,0,6,0,7,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318793
  decide +kernel

theorem step225750 : Forces 13 101 12 [1,8,4,0,11,6,0,7,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step225751 : Forces 13 101 12 [1,8,4,0,0,6,11,7,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step225752 : Forces 13 101 12 [1,8,4,0,0,6,0,7,10,11,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step147880 : Forces 13 101 11 [1,8,4,0,0,6,0,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step225748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225749⟩, step225750⟩, True.intro⟩, step225751⟩, True.intro⟩, True.intro⟩, step225752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147881 : Forces 13 101 11 [1,8,4,0,0,6,0,7,0,10,3,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step86485 : Forces 13 101 10 [1,8,4,0,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step147876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147877⟩, step147878⟩, True.intro⟩, step147879⟩, True.intro⟩, step147880⟩, step147881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41895 : Forces 13 101 9 [1,8,4,0,0,6,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step86485
  decide +kernel

theorem step86486 : Forces 13 101 10 [1,0,4,8,0,6,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step86487 : Forces 13 101 10 [1,9,4,8,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step86488 : Forces 13 101 10 [1,0,4,8,9,6,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step147882 : Forces 13 101 11 [1,0,4,8,0,6,9,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step147883 : Forces 13 101 11 [1,10,4,8,0,6,9,7,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step147884 : Forces 13 101 11 [1,0,4,8,10,6,9,7,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step225753 : Forces 13 101 12 [1,0,4,8,0,6,9,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step225754 : Forces 13 101 12 [1,11,4,8,0,6,9,7,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step225755 : Forces 13 101 12 [1,0,4,8,11,6,9,7,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step225756 : Forces 13 101 12 [1,0,4,8,0,6,9,7,10,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step147885 : Forces 13 101 11 [1,0,4,8,0,6,9,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step225753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225754⟩, True.intro⟩, True.intro⟩, step225755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147886 : Forces 13 101 11 [1,0,4,8,0,6,9,7,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86489 : Forces 13 101 10 [1,0,4,8,0,6,9,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step147882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147883⟩, True.intro⟩, True.intro⟩, step147884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147885⟩, step147886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147887 : Forces 13 101 11 [1,0,4,8,0,6,0,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step387676 : Forces 13 101 14 [1,10,4,8,0,6,0,7,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step387677 : Forces 13 101 14 [1,10,4,8,13,6,0,7,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step450305 : Forces 13 101 18 [1,10,4,8,0,6,13,7,9,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step450306 : Forces 13 101 18 [1,10,4,8,17,6,13,7,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step450307 : Forces 13 101 18 [1,10,4,8,0,6,13,7,9,17,3,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step448364 : Forces 13 101 17 [1,10,4,8,0,6,13,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step450305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441514 : Forces 13 101 16 [1,10,4,8,0,6,13,7,9,0,3,2] [] Required := by
  refine advance 7 9 ?_ step448364
  decide +kernel

theorem step424529 : Forces 13 101 15 [1,10,4,8,0,6,13,7,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441514
  decide +kernel

theorem step387678 : Forces 13 101 14 [1,10,4,8,0,6,13,7,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step424529
  decide +kernel

theorem step387679 : Forces 13 101 14 [1,10,4,8,0,6,0,7,9,13,3,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step318794 : Forces 13 101 13 [1,10,4,8,0,6,0,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step387676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387677⟩, True.intro⟩, step387678⟩, True.intro⟩, True.intro⟩, step387679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225757 : Forces 13 101 12 [1,10,4,8,0,6,0,7,9,0,3,2] [] Required := by
  refine advance 2 4 ?_ step318794
  decide +kernel

theorem step147888 : Forces 13 101 11 [1,10,4,8,0,6,0,7,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step225757
  decide +kernel

theorem step147889 : Forces 13 101 11 [1,0,4,8,10,6,0,7,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step147890 : Forces 13 101 11 [1,0,4,8,0,6,10,7,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step147891 : Forces 13 101 11 [1,0,4,8,0,6,0,7,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step86490 : Forces 13 101 10 [1,0,4,8,0,6,0,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step147887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147888⟩, True.intro⟩, True.intro⟩, step147889⟩, True.intro⟩, step147890⟩, True.intro⟩, True.intro⟩, step147891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86491 : Forces 13 101 10 [1,0,4,8,0,6,0,7,0,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step41896 : Forces 13 101 9 [1,0,4,8,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step86486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86487⟩, True.intro⟩, True.intro⟩, step86488⟩, True.intro⟩, step86489⟩, True.intro⟩, step86490⟩, step86491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86492 : Forces 13 101 10 [1,0,4,0,8,6,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step86493 : Forces 13 101 10 [1,9,4,0,8,6,0,7,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step86494 : Forces 13 101 10 [1,0,4,9,8,6,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step147892 : Forces 13 101 11 [1,0,4,0,8,6,9,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step147893 : Forces 13 101 11 [1,10,4,0,8,6,9,7,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step147894 : Forces 13 101 11 [1,0,4,10,8,6,9,7,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step225758 : Forces 13 101 12 [1,0,4,0,8,6,9,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225759 : Forces 13 101 12 [1,11,4,0,8,6,9,7,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step225760 : Forces 13 101 12 [1,0,4,11,8,6,9,7,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step225761 : Forces 13 101 12 [1,0,4,0,8,6,9,7,10,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step147895 : Forces 13 101 11 [1,0,4,0,8,6,9,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step225758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225759⟩, True.intro⟩, step225760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147896 : Forces 13 101 11 [1,0,4,0,8,6,9,7,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86495 : Forces 13 101 10 [1,0,4,0,8,6,9,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step147892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147893⟩, True.intro⟩, step147894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147895⟩, step147896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147897 : Forces 13 101 11 [1,0,4,0,8,6,0,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step147898 : Forces 13 101 11 [1,10,4,0,8,6,0,7,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step147899 : Forces 13 101 11 [1,0,4,10,8,6,0,7,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step147900 : Forces 13 101 11 [1,0,4,0,8,6,10,7,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step147901 : Forces 13 101 11 [1,0,4,0,8,6,0,7,9,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1320e610728d1883122082),(834,p 0x890730b10830e1882),(833,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step86496 : Forces 13 101 10 [1,0,4,0,8,6,0,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step147897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147898⟩, True.intro⟩, step147899⟩, True.intro⟩, True.intro⟩, step147900⟩, True.intro⟩, True.intro⟩, step147901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86497 : Forces 13 101 10 [1,0,4,0,8,6,0,7,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step41897 : Forces 13 101 9 [1,0,4,0,8,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step86492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86493⟩, True.intro⟩, step86494⟩, True.intro⟩, True.intro⟩, step86495⟩, True.intro⟩, step86496⟩, step86497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86498 : Forces 13 101 10 [1,0,4,0,0,6,8,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step86499 : Forces 13 101 10 [1,9,4,0,0,6,8,7,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step147902 : Forces 13 101 11 [1,0,4,9,0,6,8,7,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step147903 : Forces 13 101 11 [1,10,4,9,0,6,8,7,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step147904 : Forces 13 101 11 [1,0,4,9,10,6,8,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step225762 : Forces 13 101 12 [1,0,4,9,0,6,8,7,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step225763 : Forces 13 101 12 [1,11,4,9,0,6,8,7,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step225764 : Forces 13 101 12 [1,0,4,9,11,6,8,7,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step225765 : Forces 13 101 12 [1,0,4,9,0,6,8,7,10,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step147905 : Forces 13 101 11 [1,0,4,9,0,6,8,7,10,0,3,2] [] Required := by
  refine splitGap ?_ step225762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225763⟩, True.intro⟩, True.intro⟩, step225764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147906 : Forces 13 101 11 [1,0,4,9,0,6,8,7,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86500 : Forces 13 101 10 [1,0,4,9,0,6,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step147902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147903⟩, True.intro⟩, True.intro⟩, step147904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147905⟩, step147906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86501 : Forces 13 101 10 [1,0,4,0,9,6,8,7,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step147907 : Forces 13 101 11 [1,0,4,0,0,6,8,7,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step147908 : Forces 13 101 11 [1,10,4,0,0,6,8,7,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step147909 : Forces 13 101 11 [1,0,4,10,0,6,8,7,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step147910 : Forces 13 101 11 [1,0,4,0,10,6,8,7,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step147911 : Forces 13 101 11 [1,0,4,0,0,6,8,7,9,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86502 : Forces 13 101 10 [1,0,4,0,0,6,8,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step147907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147908⟩, True.intro⟩, step147909⟩, step147910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86503 : Forces 13 101 10 [1,0,4,0,0,6,8,7,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step41898 : Forces 13 101 9 [1,0,4,0,0,6,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step86498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86499⟩, True.intro⟩, step86500⟩, step86501⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86502⟩, step86503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86504 : Forces 13 101 10 [1,0,4,0,0,6,0,7,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step225766 : Forces 13 101 12 [1,9,4,0,0,6,0,7,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step225767 : Forces 13 101 12 [1,9,4,11,0,6,0,7,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step318795 : Forces 13 101 13 [1,9,4,0,11,6,0,7,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step318796 : Forces 13 101 13 [1,9,4,12,11,6,0,7,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step448365 : Forces 13 101 17 [1,9,4,0,11,6,12,7,8,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448366 : Forces 13 101 17 [1,9,4,16,11,6,12,7,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step448367 : Forces 13 101 17 [1,9,4,0,11,6,12,7,8,16,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step441515 : Forces 13 101 16 [1,9,4,0,11,6,12,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step448365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424530 : Forces 13 101 15 [1,9,4,0,11,6,12,7,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step441515
  decide +kernel

theorem step387680 : Forces 13 101 14 [1,9,4,0,11,6,12,7,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424530
  decide +kernel

theorem step318797 : Forces 13 101 13 [1,9,4,0,11,6,12,7,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387680
  decide +kernel

theorem step318798 : Forces 13 101 13 [1,9,4,0,11,6,0,7,8,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step225768 : Forces 13 101 12 [1,9,4,0,11,6,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step318795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318796⟩, True.intro⟩, True.intro⟩, step318797⟩, True.intro⟩, True.intro⟩, step318798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318799 : Forces 13 101 13 [1,9,4,0,0,6,11,7,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step318800 : Forces 13 101 13 [1,9,4,12,0,6,11,7,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step318801 : Forces 13 101 13 [1,9,4,0,12,6,11,7,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step318802 : Forces 13 101 13 [1,9,4,0,0,6,11,7,8,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step225769 : Forces 13 101 12 [1,9,4,0,0,6,11,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step318799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318800⟩, step318801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225770 : Forces 13 101 12 [1,9,4,0,0,6,0,7,8,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step147912 : Forces 13 101 11 [1,9,4,0,0,6,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step225766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225767⟩, step225768⟩, True.intro⟩, step225769⟩, True.intro⟩, True.intro⟩, step225770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86505 : Forces 13 101 10 [1,9,4,0,0,6,0,7,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step147912
  decide +kernel

theorem step147913 : Forces 13 101 11 [1,0,4,9,0,6,0,7,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step147914 : Forces 13 101 11 [1,10,4,9,0,6,0,7,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step147915 : Forces 13 101 11 [1,0,4,9,10,6,0,7,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step225771 : Forces 13 101 12 [1,0,4,9,0,6,10,7,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step225772 : Forces 13 101 12 [1,11,4,9,0,6,10,7,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step225773 : Forces 13 101 12 [1,0,4,9,11,6,10,7,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step225774 : Forces 13 101 12 [1,0,4,9,0,6,10,7,8,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step147916 : Forces 13 101 11 [1,0,4,9,0,6,10,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step225771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225772⟩, True.intro⟩, True.intro⟩, step225773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147917 : Forces 13 101 11 [1,0,4,9,0,6,0,7,8,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86506 : Forces 13 101 10 [1,0,4,9,0,6,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step147913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147914⟩, True.intro⟩, True.intro⟩, step147915⟩, True.intro⟩, step147916⟩, True.intro⟩, True.intro⟩, step147917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86507 : Forces 13 101 10 [1,0,4,0,9,6,0,7,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step86508 : Forces 13 101 10 [1,0,4,0,0,6,9,7,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step86509 : Forces 13 101 10 [1,0,4,0,0,6,0,7,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step41899 : Forces 13 101 9 [1,0,4,0,0,6,0,7,8,0,3,2] [] Required := by
  refine splitGap ?_ step86504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86505⟩, True.intro⟩, step86506⟩, step86507⟩, True.intro⟩, step86508⟩, True.intro⟩, True.intro⟩, step86509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86510 : Forces 13 101 10 [1,0,4,0,0,6,0,7,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step86511 : Forces 13 101 10 [1,9,4,0,0,6,0,7,0,8,3,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step86512 : Forces 13 101 10 [1,0,4,9,0,6,0,7,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step147918 : Forces 13 101 11 [1,0,4,0,9,6,0,7,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step147919 : Forces 13 101 11 [1,10,4,0,9,6,0,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step147920 : Forces 13 101 11 [1,0,4,10,9,6,0,7,0,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step318803 : Forces 13 101 13 [1,0,4,0,9,6,10,7,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step318804 : Forces 13 101 13 [1,12,4,0,9,6,10,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step318805 : Forces 13 101 13 [1,0,4,12,9,6,10,7,0,8,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step318806 : Forces 13 101 13 [1,0,4,0,9,6,10,7,12,8,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step225775 : Forces 13 101 12 [1,0,4,0,9,6,10,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step318803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318804⟩, True.intro⟩, step318805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147921 : Forces 13 101 11 [1,0,4,0,9,6,10,7,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step225775
  decide +kernel

theorem step147922 : Forces 13 101 11 [1,0,4,0,9,6,0,7,10,8,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1320e610728d1883122082),(834,p 0x890730b10830e1882),(833,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step86513 : Forces 13 101 10 [1,0,4,0,9,6,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step147918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147919⟩, True.intro⟩, step147920⟩, True.intro⟩, True.intro⟩, step147921⟩, True.intro⟩, step147922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147923 : Forces 13 101 11 [1,0,4,0,0,6,9,7,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step147924 : Forces 13 101 11 [1,10,4,0,0,6,9,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step318807 : Forces 13 101 13 [1,0,4,10,0,6,9,7,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step318808 : Forces 13 101 13 [1,12,4,10,0,6,9,7,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step318809 : Forces 13 101 13 [1,0,4,10,12,6,9,7,0,8,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step318810 : Forces 13 101 13 [1,0,4,10,0,6,9,7,12,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step225776 : Forces 13 101 12 [1,0,4,10,0,6,9,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step318807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318808⟩, True.intro⟩, True.intro⟩, step318809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147925 : Forces 13 101 11 [1,0,4,10,0,6,9,7,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step225776
  decide +kernel

theorem step147926 : Forces 13 101 11 [1,0,4,0,10,6,9,7,0,8,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step147927 : Forces 13 101 11 [1,0,4,0,0,6,9,7,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x44f1483162882),(1,p 0x3cd1083122082),(1,p 0xd14840e1882)] ?_
  decide +kernel

theorem step86514 : Forces 13 101 10 [1,0,4,0,0,6,9,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step147923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147924⟩, True.intro⟩, step147925⟩, step147926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86515 : Forces 13 101 10 [1,0,4,0,0,6,0,7,9,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step41900 : Forces 13 101 9 [1,0,4,0,0,6,0,7,0,8,3,2] [] Required := by
  refine splitGap ?_ step86510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86511⟩, True.intro⟩, step86512⟩, step86513⟩, True.intro⟩, step86514⟩, True.intro⟩, step86515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19038 : Forces 13 101 8 [1,0,4,0,0,6,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step41894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41895⟩, True.intro⟩, step41896⟩, step41897⟩, True.intro⟩, step41898⟩, True.intro⟩, step41899⟩, step41900⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
