import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7302 : Forces 13 101 7 [1,0,4,0,3,0,5,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f1483162882),(1,p 0x196594c941c88e628d1083122082),(1,p 0x6594d321071e318a14840e1882)] ?_
  decide +kernel

theorem step35679 : Forces 13 101 9 [1,6,4,0,3,0,5,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step35680 : Forces 13 101 9 [1,6,4,8,3,0,5,0,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 11 ?_
  decide +kernel

theorem step35681 : Forces 13 101 9 [1,6,4,0,3,8,5,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step35682 : Forces 13 101 9 [1,6,4,0,3,0,5,8,0,0,0,2] [] Required := by
  refine priced 10000 [(741,p 0x65964a4a0524e44831468a41852082902),(370,p 0x6595ca4a04a4e44831468a41852082902),(370,p 0x65525291a318a),(1482,p 0x195494a4318c)] ?_
  decide +kernel

theorem step75879 : Forces 13 101 10 [1,6,4,0,3,0,5,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step75880 : Forces 13 101 10 [1,6,4,9,3,0,5,0,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step75881 : Forces 13 101 10 [1,6,4,0,3,9,5,0,8,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a499290712830941478e41862083102),(1429,p 0x1954a5244210)] ?_
  decide +kernel

theorem step75882 : Forces 13 101 10 [1,6,4,0,3,0,5,9,8,0,0,2] [] Required := by
  refine priced 9996 [(345,p 0x32c98a48c520528e4c931478c41852082902),(345,p 0x32c98a48c520528e4c931468a41852082902),(344,p 0x32c98a48b520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step305648 : Forces 13 101 13 [1,6,4,0,3,0,5,0,8,9,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step305649 : Forces 13 101 13 [1,6,4,12,3,0,5,0,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step305650 : Forces 13 101 13 [1,6,4,0,3,12,5,0,8,9,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step305651 : Forces 13 101 13 [1,6,4,0,3,0,5,12,8,9,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step378508 : Forces 13 101 14 [1,6,4,0,3,0,5,0,8,9,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step378509 : Forces 13 101 14 [1,6,4,13,3,0,5,0,8,9,12,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step378510 : Forces 13 101 14 [1,6,4,0,3,13,5,0,8,9,12,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step378511 : Forces 13 101 14 [1,6,4,0,3,0,5,13,8,9,12,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step305652 : Forces 13 101 13 [1,6,4,0,3,0,5,0,8,9,12,2] [] Required := by
  refine splitGap ?_ step378508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378509⟩, True.intro⟩, step378510⟩, True.intro⟩, step378511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212866 : Forces 13 101 12 [1,6,4,0,3,0,5,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step305648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305649⟩, True.intro⟩, step305650⟩, True.intro⟩, step305651⟩, True.intro⟩, True.intro⟩, step305652⟩, True.intro⟩
  decide +kernel

theorem step135964 : Forces 13 101 11 [1,6,4,0,3,0,5,0,8,9,0,2] [] Required := by
  refine advance 0 3 ?_ step212866
  decide +kernel

theorem step75883 : Forces 13 101 10 [1,6,4,0,3,0,5,0,8,9,0,2] [] Required := by
  refine advance 1 3 ?_ step135964
  decide +kernel

theorem step75884 : Forces 13 101 10 [1,6,4,0,3,0,5,0,8,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step35683 : Forces 13 101 9 [1,6,4,0,3,0,5,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step75879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75880⟩, True.intro⟩, step75881⟩, True.intro⟩, step75882⟩, True.intro⟩, step75883⟩, step75884⟩, True.intro⟩
  decide +kernel

theorem step75885 : Forces 13 101 10 [1,6,4,0,3,0,5,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step75886 : Forces 13 101 10 [1,6,4,9,3,0,5,0,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step75887 : Forces 13 101 10 [1,6,4,0,3,9,5,0,0,8,0,2] [] Required := by
  refine priced 10006 [(556,p 0x3262d4659290714830941478e41862083102),(1111,p 0xc98b51544841c2908),(555,p 0x316b264210)] ?_
  decide +kernel

theorem step75888 : Forces 13 101 10 [1,6,4,0,3,0,5,9,0,8,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464a4a0524e44831468a41852082902),(834,p 0x64c5a8a92940f1cc5162106),(833,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step305653 : Forces 13 101 13 [1,6,4,0,3,0,5,0,9,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step305654 : Forces 13 101 13 [1,6,4,12,3,0,5,0,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step305655 : Forces 13 101 13 [1,6,4,0,3,12,5,0,9,8,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step305656 : Forces 13 101 13 [1,6,4,0,3,0,5,12,9,8,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step378512 : Forces 13 101 14 [1,6,4,0,3,0,5,0,9,8,12,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step378513 : Forces 13 101 14 [1,6,4,13,3,0,5,0,9,8,12,2] [] Required := by
  refine collision 2 5 9 11 20 ?_
  decide +kernel

theorem step438842 : Forces 13 101 16 [1,6,4,0,3,13,5,0,9,8,12,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step438843 : Forces 13 101 16 [1,6,4,15,3,13,5,0,9,8,12,2] [] Required := by
  refine collision 2 5 9 12 22 ?_
  decide +kernel

theorem step438844 : Forces 13 101 16 [1,6,4,0,3,13,5,15,9,8,12,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step419162 : Forces 13 101 15 [1,6,4,0,3,13,5,0,9,8,12,2] [] Required := by
  refine splitGap ?_ step438842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378514 : Forces 13 101 14 [1,6,4,0,3,13,5,0,9,8,12,2] [] Required := by
  refine advance 10 12 ?_ step419162
  decide +kernel

theorem step378515 : Forces 13 101 14 [1,6,4,0,3,0,5,13,9,8,12,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step305657 : Forces 13 101 13 [1,6,4,0,3,0,5,0,9,8,12,2] [] Required := by
  refine splitGap ?_ step378512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378513⟩, True.intro⟩, step378514⟩, True.intro⟩, step378515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212867 : Forces 13 101 12 [1,6,4,0,3,0,5,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step305653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305654⟩, True.intro⟩, step305655⟩, True.intro⟩, step305656⟩, True.intro⟩, True.intro⟩, step305657⟩, True.intro⟩
  decide +kernel

theorem step135965 : Forces 13 101 11 [1,6,4,0,3,0,5,0,9,8,0,2] [] Required := by
  refine advance 0 3 ?_ step212867
  decide +kernel

theorem step75889 : Forces 13 101 10 [1,6,4,0,3,0,5,0,9,8,0,2] [] Required := by
  refine advance 1 3 ?_ step135965
  decide +kernel

theorem step75890 : Forces 13 101 10 [1,6,4,0,3,0,5,0,0,8,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step35684 : Forces 13 101 9 [1,6,4,0,3,0,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step75885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75886⟩, True.intro⟩, step75887⟩, True.intro⟩, step75888⟩, step75889⟩, True.intro⟩, step75890⟩, True.intro⟩
  decide +kernel

theorem step35685 : Forces 13 101 9 [1,6,4,0,3,0,5,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step15902 : Forces 13 101 8 [1,6,4,0,3,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step35679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35680⟩, True.intro⟩, step35681⟩, True.intro⟩, step35682⟩, step35683⟩, step35684⟩, step35685⟩, True.intro⟩
  decide +kernel

theorem step7303 : Forces 13 101 7 [1,6,4,0,3,0,5,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step15902
  decide +kernel

theorem step7304 : Forces 13 101 7 [1,0,4,6,3,0,5,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659659250726418a1cc4162882),(1,p 0x659653250722398a18c4122082),(1,p 0x32ca6990838f18c50e1882)] ?_
  decide +kernel

theorem step7305 : Forces 13 101 7 [1,0,4,0,3,6,5,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step15903 : Forces 13 101 8 [1,0,4,0,3,0,5,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step15904 : Forces 13 101 8 [1,7,4,0,3,0,5,6,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step15905 : Forces 13 101 8 [1,0,4,7,3,0,5,6,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step15906 : Forces 13 101 8 [1,0,4,0,3,7,5,6,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step15907 : Forces 13 101 8 [1,0,4,0,3,0,5,6,7,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step35686 : Forces 13 101 9 [1,0,4,0,3,0,5,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step35687 : Forces 13 101 9 [1,8,4,0,3,0,5,6,0,7,0,2] [] Required := by
  refine priced 9998 [(769,p 0x3262d464a4a0524e44831468a41852082902),(769,p 0xc98b515292812939120c5162906),(1154,p 0x62d6)] ?_
  decide +kernel

theorem step35688 : Forces 13 101 9 [1,0,4,8,3,0,5,6,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step35689 : Forces 13 101 9 [1,0,4,0,3,8,5,6,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step35690 : Forces 13 101 9 [1,0,4,0,3,0,5,6,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step75891 : Forces 13 101 10 [1,0,4,0,3,0,5,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step75892 : Forces 13 101 10 [1,9,4,0,3,0,5,6,0,7,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step75893 : Forces 13 101 10 [1,0,4,9,3,0,5,6,0,7,8,2] [] Required := by
  refine priced 10000 [(48,p 0x64c4a05a4e549314418820c31a3082),(104,p 0x64c4a05a4e54931439881cc31a3082),(48,p 0x64c4a05a4e54831439881cc31a3082),(19,p 0x64c4a05a4e44831439881cc3162882),(200,p 0x64c4a05a4e448314318818c3162882),(200,p 0x64c4a0524e448314318818c3162882),(19,p 0x64b4a0524e448314318818c3162882),(19,p 0x192d2822398a18c4162882),(57,p 0xc9694111cc5122082),(38,p 0xc9494111cc5122082),(19,p 0xa94941118c5122082),(915,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step75894 : Forces 13 101 10 [1,0,4,0,3,9,5,6,0,7,8,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step75895 : Forces 13 101 10 [1,0,4,0,3,0,5,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step35691 : Forces 13 101 9 [1,0,4,0,3,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step75891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75892⟩, True.intro⟩, step75893⟩, True.intro⟩, step75894⟩, True.intro⟩, True.intro⟩, step75895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15908 : Forces 13 101 8 [1,0,4,0,3,0,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step35686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35687⟩, True.intro⟩, step35688⟩, True.intro⟩, step35689⟩, True.intro⟩, True.intro⟩, step35690⟩, True.intro⟩, step35691⟩, True.intro⟩
  decide +kernel

theorem step35692 : Forces 13 101 9 [1,0,4,0,3,0,5,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step35693 : Forces 13 101 9 [1,8,4,0,3,0,5,6,0,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35694 : Forces 13 101 9 [1,0,4,8,3,0,5,6,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step35695 : Forces 13 101 9 [1,0,4,0,3,8,5,6,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step35696 : Forces 13 101 9 [1,0,4,0,3,0,5,6,8,0,7,2] [] Required := by
  refine priced 10000 [(577,p 0x19314918a40c51c992628f1883162882),(192,p 0x19314918a40c51c992628d1883162882),(769,p 0x294a0e630910830e1882),(97,p 0xc630910830e1882),(96,p 0x18c60e1882)] ?_
  decide +kernel

theorem step135966 : Forces 13 101 11 [1,0,4,0,3,0,5,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step135967 : Forces 13 101 11 [1,10,4,0,3,0,5,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step135968 : Forces 13 101 11 [1,0,4,10,3,0,5,6,0,8,7,2] [] Required := by
  refine collision 2 5 9 12 17 ?_
  decide +kernel

theorem step135969 : Forces 13 101 11 [1,0,4,0,3,10,5,6,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step135970 : Forces 13 101 11 [1,0,4,0,3,0,5,6,10,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step75896 : Forces 13 101 10 [1,0,4,0,3,0,5,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step135966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135967⟩, True.intro⟩, step135968⟩, True.intro⟩, step135969⟩, True.intro⟩, True.intro⟩, step135970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35697 : Forces 13 101 9 [1,0,4,0,3,0,5,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step75896
  decide +kernel

theorem step15909 : Forces 13 101 8 [1,0,4,0,3,0,5,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step35692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35693⟩, True.intro⟩, step35694⟩, True.intro⟩, step35695⟩, True.intro⟩, True.intro⟩, step35696⟩, step35697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7306 : Forces 13 101 7 [1,0,4,0,3,0,5,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step15903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15904⟩, True.intro⟩, step15905⟩, True.intro⟩, step15906⟩, True.intro⟩, True.intro⟩, step15907⟩, step15908⟩, step15909⟩, True.intro⟩
  decide +kernel

theorem step15910 : Forces 13 101 8 [1,0,4,0,3,0,5,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step75897 : Forces 13 101 10 [1,7,4,0,3,0,5,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step75898 : Forces 13 101 10 [1,7,4,9,3,0,5,0,6,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75899 : Forces 13 101 10 [1,7,4,0,3,9,5,0,6,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step75900 : Forces 13 101 10 [1,7,4,0,3,0,5,9,6,0,0,2] [] Required := by
  refine priced 9996 [(345,p 0x32c98a48c520528e4c931478c41852082902),(345,p 0x32c98a48c520528e4c931468a41852082902),(344,p 0x32c98a48b520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step135971 : Forces 13 101 11 [1,7,4,0,3,0,5,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step135972 : Forces 13 101 11 [1,7,4,10,3,0,5,0,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step135973 : Forces 13 101 11 [1,7,4,0,3,10,5,0,6,9,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step135974 : Forces 13 101 11 [1,7,4,0,3,0,5,10,6,9,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step135975 : Forces 13 101 11 [1,7,4,0,3,0,5,0,6,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75901 : Forces 13 101 10 [1,7,4,0,3,0,5,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step135971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135972⟩, True.intro⟩, step135973⟩, True.intro⟩, step135974⟩, True.intro⟩, True.intro⟩, step135975⟩, True.intro⟩
  decide +kernel

theorem step75902 : Forces 13 101 10 [1,7,4,0,3,0,5,0,6,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35698 : Forces 13 101 9 [1,7,4,0,3,0,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step75897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75898⟩, True.intro⟩, step75899⟩, True.intro⟩, step75900⟩, True.intro⟩, step75901⟩, step75902⟩, True.intro⟩
  decide +kernel

theorem step15911 : Forces 13 101 8 [1,7,4,0,3,0,5,0,6,0,0,2] [] Required := by
  refine advance 0 2 ?_ step35698
  decide +kernel

theorem step15912 : Forces 13 101 8 [1,0,4,7,3,0,5,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a499250726418a1cc4162882),(1,p 0x32c98a493250722398a18c4122082),(1,p 0x64c528990838f18c50e1882)] ?_
  decide +kernel

theorem step15913 : Forces 13 101 8 [1,0,4,0,3,7,5,0,6,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step15914 : Forces 13 101 8 [1,0,4,0,3,0,5,7,6,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step15915 : Forces 13 101 8 [1,0,4,0,3,0,5,0,6,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step35699 : Forces 13 101 9 [1,0,4,0,3,0,5,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step35700 : Forces 13 101 9 [1,8,4,0,3,0,5,0,6,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35701 : Forces 13 101 9 [1,0,4,8,3,0,5,0,6,0,7,2] [] Required := by
  refine priced 10004 [(385,p 0x19314932620e4c831441881cc3162882),(192,p 0xc98a495250722398a1cc4162882),(577,p 0xc98a495250722398a1cc4122082),(961,p 0xa1082)] ?_
  decide +kernel

theorem step35702 : Forces 13 101 9 [1,0,4,0,3,8,5,0,6,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x1931492e520e250612828f1c83162882),(1,p 0xc98a493250710830b14830e1882),(1,p 0x294a0e1882)] ?_
  decide +kernel

theorem step35703 : Forces 13 101 9 [1,0,4,0,3,0,5,8,6,0,7,2] [] Required := by
  refine priced 10000 [(577,p 0x19314918a40c51c992628f1883162882),(192,p 0x19314918a40c51c992628d1883162882),(769,p 0x294a0e630910830e1882),(97,p 0xc630910830e1882),(96,p 0x18c60e1882)] ?_
  decide +kernel

theorem step35704 : Forces 13 101 9 [1,0,4,0,3,0,5,0,6,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step15916 : Forces 13 101 8 [1,0,4,0,3,0,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step35699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35700⟩, True.intro⟩, step35701⟩, True.intro⟩, step35702⟩, True.intro⟩, step35703⟩, True.intro⟩, step35704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7307 : Forces 13 101 7 [1,0,4,0,3,0,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step15910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15911⟩, True.intro⟩, step15912⟩, True.intro⟩, step15913⟩, True.intro⟩, step15914⟩, True.intro⟩, step15915⟩, step15916⟩, True.intro⟩
  decide +kernel

theorem step15917 : Forces 13 101 8 [1,0,4,0,3,0,5,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f1483162882),(1,p 0xc98b5194c941c88e628d1083122082),(1,p 0x3262d44d321071e318a14840e1882)] ?_
  decide +kernel

theorem step75903 : Forces 13 101 10 [1,7,4,0,3,0,5,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step75904 : Forces 13 101 10 [1,7,4,9,3,0,5,0,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75905 : Forces 13 101 10 [1,7,4,0,3,9,5,0,0,6,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step135976 : Forces 13 101 11 [1,7,4,0,3,0,5,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step135977 : Forces 13 101 11 [1,7,4,10,3,0,5,9,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step135978 : Forces 13 101 11 [1,7,4,0,3,10,5,9,0,6,0,2] [] Required := by
  refine priced 2001 [(91,p 0x19316a326250292714930949488e41862083102),(250,p 0x3262d45494a02908),(68,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step135979 : Forces 13 101 11 [1,7,4,0,3,0,5,9,10,6,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135980 : Forces 13 101 11 [1,7,4,0,3,0,5,9,0,6,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75906 : Forces 13 101 10 [1,7,4,0,3,0,5,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step135976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135977⟩, True.intro⟩, step135978⟩, True.intro⟩, True.intro⟩, step135979⟩, True.intro⟩, step135980⟩, True.intro⟩
  decide +kernel

theorem step75907 : Forces 13 101 10 [1,7,4,0,3,0,5,0,9,6,0,2] [] Required := by
  refine priced 10000 [(769,p 0x3262d431692a520e44831468a41852082902),(385,p 0xc98b50c5a4a92838f1cc5162906),(384,p 0x64c5a8990838f1cc5162106),(385,p 0x19316a22420e3c73142108)] ?_
  decide +kernel

theorem step75908 : Forces 13 101 10 [1,7,4,0,3,0,5,0,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35705 : Forces 13 101 9 [1,7,4,0,3,0,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step75903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75904⟩, True.intro⟩, step75905⟩, True.intro⟩, step75906⟩, step75907⟩, True.intro⟩, step75908⟩, True.intro⟩
  decide +kernel

theorem step15918 : Forces 13 101 8 [1,7,4,0,3,0,5,0,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step35705
  decide +kernel

theorem step15919 : Forces 13 101 8 [1,0,4,7,3,0,5,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4659250726418a1cc4162882),(1,p 0x3262d4653250722398a18c4122082),(1,p 0x19316a26990838f18c50e1882)] ?_
  decide +kernel

theorem step15920 : Forces 13 101 8 [1,0,4,0,3,7,5,0,0,6,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step35706 : Forces 13 101 9 [1,0,4,0,3,0,5,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step35707 : Forces 13 101 9 [1,8,4,0,3,0,5,7,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step35708 : Forces 13 101 9 [1,0,4,8,3,0,5,7,0,6,0,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step35709 : Forces 13 101 9 [1,0,4,0,3,8,5,7,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step35710 : Forces 13 101 9 [1,0,4,0,3,0,5,7,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step75909 : Forces 13 101 10 [1,0,4,0,3,0,5,7,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step75910 : Forces 13 101 10 [1,9,4,0,3,0,5,7,0,6,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step75911 : Forces 13 101 10 [1,0,4,9,3,0,5,7,0,6,8,2] [] Required := by
  refine collision 2 5 9 12 16 ?_
  decide +kernel

theorem step75912 : Forces 13 101 10 [1,0,4,0,3,9,5,7,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step75913 : Forces 13 101 10 [1,0,4,0,3,0,5,7,9,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step35711 : Forces 13 101 9 [1,0,4,0,3,0,5,7,0,6,8,2] [] Required := by
  refine splitGap ?_ step75909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75910⟩, True.intro⟩, step75911⟩, True.intro⟩, step75912⟩, True.intro⟩, True.intro⟩, step75913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15921 : Forces 13 101 8 [1,0,4,0,3,0,5,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step35706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35707⟩, True.intro⟩, step35708⟩, True.intro⟩, step35709⟩, True.intro⟩, True.intro⟩, step35710⟩, True.intro⟩, step35711⟩, True.intro⟩
  decide +kernel

theorem step15922 : Forces 13 101 8 [1,0,4,0,3,0,5,0,7,6,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step35712 : Forces 13 101 9 [1,0,4,0,3,0,5,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step35713 : Forces 13 101 9 [1,8,4,0,3,0,5,0,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step35714 : Forces 13 101 9 [1,0,4,8,3,0,5,0,0,6,7,2] [] Required := by
  refine collision 2 5 9 12 15 ?_
  decide +kernel

theorem step35715 : Forces 13 101 9 [1,0,4,0,3,8,5,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step35716 : Forces 13 101 9 [1,0,4,0,3,0,5,8,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step35717 : Forces 13 101 9 [1,0,4,0,3,0,5,0,8,6,7,2] [] Required := by
  refine priced 10000 [(357,p 0x64c41c890628f1883162882),(714,p 0x4c841c88e628b14830e1882),(1072,p 0x44841c78c628b10830e1882),(714,p 0x4210)] ?_
  decide +kernel

theorem step15923 : Forces 13 101 8 [1,0,4,0,3,0,5,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step35712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35713⟩, True.intro⟩, step35714⟩, True.intro⟩, step35715⟩, True.intro⟩, step35716⟩, step35717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7308 : Forces 13 101 7 [1,0,4,0,3,0,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step15917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15918⟩, True.intro⟩, step15919⟩, True.intro⟩, step15920⟩, True.intro⟩, step15921⟩, step15922⟩, True.intro⟩, step15923⟩, True.intro⟩
  decide +kernel

theorem step15924 : Forces 13 101 8 [1,0,4,0,3,0,5,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step15925 : Forces 13 101 8 [1,7,4,0,3,0,5,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15926 : Forces 13 101 8 [1,0,4,7,3,0,5,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step15927 : Forces 13 101 8 [1,0,4,0,3,7,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x32caa4a0e250612828f1c83162882),(714,p 0x32ca64a0e210610828d14830e1882),(715,p 0xcaa990838b10830e1882),(357,p 0x55321080e1882)] ?_
  decide +kernel

theorem step75914 : Forces 13 101 10 [1,0,4,0,3,0,5,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step212868 : Forces 13 101 12 [1,9,4,0,3,0,5,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step212869 : Forces 13 101 12 [1,9,4,11,3,0,5,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212870 : Forces 13 101 12 [1,9,4,0,3,11,5,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step438845 : Forces 13 101 16 [1,9,4,0,3,0,5,7,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step438846 : Forces 13 101 16 [1,9,4,15,3,0,5,7,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step438847 : Forces 13 101 16 [1,9,4,0,3,15,5,7,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step438848 : Forces 13 101 16 [1,9,4,0,3,0,5,7,11,15,6,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step419163 : Forces 13 101 15 [1,9,4,0,3,0,5,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step438845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438846⟩, True.intro⟩, step438847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378516 : Forces 13 101 14 [1,9,4,0,3,0,5,7,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step419163
  decide +kernel

theorem step305658 : Forces 13 101 13 [1,9,4,0,3,0,5,7,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step378516
  decide +kernel

theorem step212871 : Forces 13 101 12 [1,9,4,0,3,0,5,7,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step305658
  decide +kernel

theorem step438849 : Forces 13 101 16 [1,9,4,0,3,0,5,7,0,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step438850 : Forces 13 101 16 [1,9,4,15,3,0,5,7,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step446846 : Forces 13 101 17 [1,9,4,0,3,15,5,7,0,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step446847 : Forces 13 101 17 [1,9,4,16,3,15,5,7,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step446848 : Forces 13 101 17 [1,9,4,0,3,15,5,7,16,11,6,2] [] Required := by
  refine collision 5 8 8 10 27 ?_
  decide +kernel

theorem step438851 : Forces 13 101 16 [1,9,4,0,3,15,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step446846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446849 : Forces 13 101 17 [1,9,4,0,3,0,5,7,15,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446850 : Forces 13 101 17 [1,9,4,16,3,0,5,7,15,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step446851 : Forces 13 101 17 [1,9,4,0,3,16,5,7,15,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step438852 : Forces 13 101 16 [1,9,4,0,3,0,5,7,15,11,6,2] [] Required := by
  refine splitGap ?_ step446849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446850⟩, True.intro⟩, step446851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419164 : Forces 13 101 15 [1,9,4,0,3,0,5,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step438849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438850⟩, True.intro⟩, step438851⟩, True.intro⟩, True.intro⟩, step438852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378517 : Forces 13 101 14 [1,9,4,0,3,0,5,7,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step419164
  decide +kernel

theorem step305659 : Forces 13 101 13 [1,9,4,0,3,0,5,7,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step378517
  decide +kernel

theorem step212872 : Forces 13 101 12 [1,9,4,0,3,0,5,7,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step305659
  decide +kernel

theorem step135981 : Forces 13 101 11 [1,9,4,0,3,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step212868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212869⟩, True.intro⟩, step212870⟩, True.intro⟩, True.intro⟩, step212871⟩, step212872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75915 : Forces 13 101 10 [1,9,4,0,3,0,5,7,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step135981
  decide +kernel

theorem step75916 : Forces 13 101 10 [1,0,4,9,3,0,5,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step75917 : Forces 13 101 10 [1,0,4,0,3,9,5,7,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step75918 : Forces 13 101 10 [1,0,4,0,3,0,5,7,9,0,6,2] [] Required := by
  refine priced 2000 [(14,p 0x19314918a40c51ca9262932483224082),(141,p 0x19314918a40c51c992628f1883162882),(14,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step135982 : Forces 13 101 11 [1,0,4,0,3,0,5,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step135983 : Forces 13 101 11 [1,10,4,0,3,0,5,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step135984 : Forces 13 101 11 [1,0,4,10,3,0,5,7,0,9,6,2] [] Required := by
  refine collision 2 5 9 12 17 ?_
  decide +kernel

theorem step135985 : Forces 13 101 11 [1,0,4,0,3,10,5,7,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step135986 : Forces 13 101 11 [1,0,4,0,3,0,5,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step75919 : Forces 13 101 10 [1,0,4,0,3,0,5,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step135982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135983⟩, True.intro⟩, step135984⟩, True.intro⟩, step135985⟩, True.intro⟩, True.intro⟩, step135986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35718 : Forces 13 101 9 [1,0,4,0,3,0,5,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step75914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75915⟩, True.intro⟩, step75916⟩, True.intro⟩, step75917⟩, True.intro⟩, True.intro⟩, step75918⟩, step75919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15928 : Forces 13 101 8 [1,0,4,0,3,0,5,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step35718
  decide +kernel

theorem step75920 : Forces 13 101 10 [1,0,4,0,3,0,5,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step212873 : Forces 13 101 12 [1,9,4,0,3,0,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212874 : Forces 13 101 12 [1,9,4,11,3,0,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212875 : Forces 13 101 12 [1,9,4,0,3,11,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step305660 : Forces 13 101 13 [1,9,4,0,3,0,5,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305661 : Forces 13 101 13 [1,9,4,12,3,0,5,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step305662 : Forces 13 101 13 [1,9,4,0,3,12,5,11,7,0,6,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40a51c78e41852082902),(1667,p 0x5294)] ?_
  decide +kernel

theorem step305663 : Forces 13 101 13 [1,9,4,0,3,0,5,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step212876 : Forces 13 101 12 [1,9,4,0,3,0,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step305660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305661⟩, True.intro⟩, step305662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212877 : Forces 13 101 12 [1,9,4,0,3,0,5,0,7,11,6,2] [] Required := by
  refine priced 5001 [(278,p 0x2a4a0e44731468a41852082902),(833,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step135987 : Forces 13 101 11 [1,9,4,0,3,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step212873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212874⟩, True.intro⟩, step212875⟩, True.intro⟩, step212876⟩, True.intro⟩, step212877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75921 : Forces 13 101 10 [1,9,4,0,3,0,5,0,7,0,6,2] [] Required := by
  refine advance 0 2 ?_ step135987
  decide +kernel

theorem step75922 : Forces 13 101 10 [1,0,4,9,3,0,5,0,7,0,6,2] [] Required := by
  refine priced 10000 [(833,p 0xc98a499250726418a1cc4162882),(417,p 0xc98a49325071e398a18c4162882)] ?_
  decide +kernel

theorem step135988 : Forces 13 101 11 [1,0,4,0,3,9,5,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step135989 : Forces 13 101 11 [1,10,4,0,3,9,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step135990 : Forces 13 101 11 [1,0,4,10,3,9,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step135991 : Forces 13 101 11 [1,0,4,0,3,9,5,10,7,0,6,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step135992 : Forces 13 101 11 [1,0,4,0,3,9,5,0,7,10,6,2] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step75923 : Forces 13 101 10 [1,0,4,0,3,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step135988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135989⟩, True.intro⟩, step135990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135991⟩, True.intro⟩, step135992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75924 : Forces 13 101 10 [1,0,4,0,3,0,5,9,7,0,6,2] [] Required := by
  refine priced 2000 [(14,p 0x19314918a40c51ca9262932483224082),(141,p 0x19314918a40c51c992628f1883162882),(14,p 0xc98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step75925 : Forces 13 101 10 [1,0,4,0,3,0,5,0,7,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step35719 : Forces 13 101 9 [1,0,4,0,3,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step75920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75921⟩, True.intro⟩, step75922⟩, True.intro⟩, step75923⟩, True.intro⟩, step75924⟩, True.intro⟩, step75925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15929 : Forces 13 101 8 [1,0,4,0,3,0,5,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step35719
  decide +kernel

theorem step75926 : Forces 13 101 10 [1,0,4,0,3,0,5,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step75927 : Forces 13 101 10 [1,9,4,0,3,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step75928 : Forces 13 101 10 [1,0,4,9,3,0,5,0,0,7,6,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step75929 : Forces 13 101 10 [1,0,4,0,3,9,5,0,0,7,6,2] [] Required := by
  refine priced 20 [(1,p 0xca6420e210610828d14830e1882),(1,p 0xca6420e210610828b14830e1882),(1,p 0xba6420e210610828b14830e1882),(1,p 0x2e990838b14830e1882),(1,p 0x2a890838b10830e1882)] ?_
  decide +kernel

theorem step135993 : Forces 13 101 11 [1,0,4,0,3,0,5,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step135994 : Forces 13 101 11 [1,10,4,0,3,0,5,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step135995 : Forces 13 101 11 [1,0,4,10,3,0,5,9,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step135996 : Forces 13 101 11 [1,0,4,0,3,10,5,9,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step135997 : Forces 13 101 11 [1,0,4,0,3,0,5,9,10,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step75930 : Forces 13 101 10 [1,0,4,0,3,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step135993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135994⟩, True.intro⟩, step135995⟩, True.intro⟩, step135996⟩, True.intro⟩, True.intro⟩, step135997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75931 : Forces 13 101 10 [1,0,4,0,3,0,5,0,9,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step35720 : Forces 13 101 9 [1,0,4,0,3,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step75926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75927⟩, True.intro⟩, step75928⟩, True.intro⟩, step75929⟩, True.intro⟩, step75930⟩, step75931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15930 : Forces 13 101 8 [1,0,4,0,3,0,5,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step35720
  decide +kernel

theorem step7309 : Forces 13 101 7 [1,0,4,0,3,0,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step15924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15925⟩, True.intro⟩, step15926⟩, True.intro⟩, step15927⟩, True.intro⟩, step15928⟩, step15929⟩, step15930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2920 : Forces 13 101 6 [1,0,4,0,3,0,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7303⟩, True.intro⟩, step7304⟩, True.intro⟩, step7305⟩, True.intro⟩, step7306⟩, step7307⟩, step7308⟩, step7309⟩, True.intro⟩
  decide +kernel

end Pure13L101
