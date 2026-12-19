import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97768 : Forces 13 101 10 [4,1,0,0,0,0,7,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step97769 : Forces 13 101 10 [4,1,9,0,0,0,7,0,3,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58841842082102),(1666,p 0x84206962108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step163741 : Forces 13 101 11 [4,1,0,9,0,0,7,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step163742 : Forces 13 101 11 [4,1,10,9,0,0,7,0,3,0,6,2] [] Required := by
  refine priced 5001 [(278,p 0x193149264a0e44f18a40a51852882942),(833,p 0x3252924c941c79a2948),(278,p 0x21081a294a)] ?_
  decide +kernel

theorem step250824 : Forces 13 101 12 [4,1,0,9,10,0,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250825 : Forces 13 101 12 [4,1,11,9,10,0,7,0,3,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step347678 : Forces 13 101 13 [4,1,0,9,10,11,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347679 : Forces 13 101 13 [4,1,12,9,10,11,7,0,3,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step347680 : Forces 13 101 13 [4,1,0,9,10,11,7,12,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step347681 : Forces 13 101 13 [4,1,0,9,10,11,7,0,3,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step250826 : Forces 13 101 12 [4,1,0,9,10,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347680⟩, True.intro⟩, step347681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250827 : Forces 13 101 12 [4,1,0,9,10,0,7,11,3,0,6,2] [] Required := by
  refine priced 20 [(2,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x18c60e18c4),(1,p 0x318c)] ?_
  decide +kernel

theorem step250828 : Forces 13 101 12 [4,1,0,9,10,0,7,0,3,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step163743 : Forces 13 101 11 [4,1,0,9,10,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250825⟩, True.intro⟩, True.intro⟩, step250826⟩, True.intro⟩, step250827⟩, True.intro⟩, step250828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250829 : Forces 13 101 12 [4,1,0,9,0,10,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step250830 : Forces 13 101 12 [4,1,11,9,0,10,7,0,3,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xc98a495250712830f18a40a51852882942),(1,p 0x193149264a0e21061e3148)] ?_
  decide +kernel

theorem step347682 : Forces 13 101 13 [4,1,0,9,11,10,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347683 : Forces 13 101 13 [4,1,12,9,11,10,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step347684 : Forces 13 101 13 [4,1,0,9,11,10,7,12,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step347685 : Forces 13 101 13 [4,1,0,9,11,10,7,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step250831 : Forces 13 101 12 [4,1,0,9,11,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347684⟩, True.intro⟩, step347685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250832 : Forces 13 101 12 [4,1,0,9,0,10,7,11,3,0,6,2] [] Required := by
  refine priced 10002 [(417,p 0x64c524629029472639482c518828c2),(625,p 0x32629229481e31482c518820c2),(208,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step250833 : Forces 13 101 12 [4,1,0,9,0,10,7,0,3,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step163744 : Forces 13 101 11 [4,1,0,9,0,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250830⟩, True.intro⟩, step250831⟩, True.intro⟩, True.intro⟩, step250832⟩, True.intro⟩, step250833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163745 : Forces 13 101 11 [4,1,0,9,0,0,7,10,3,0,6,2] [] Required := by
  refine priced 40 [(3,p 0x19314918a40a51c9a239482c518828c2),(1,p 0x19314918a40a51c99e31482c518828c2),(2,p 0xd14a50e18c4),(4,p 0x318c)] ?_
  decide +kernel

theorem step163746 : Forces 13 101 11 [4,1,0,9,0,0,7,0,3,10,6,2] [] Required := by
  refine priced 10003 [(476,p 0x64a41c89e39482c518820c2),(238,p 0x54941c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step97770 : Forces 13 101 10 [4,1,0,9,0,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step163741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163742⟩, True.intro⟩, step163743⟩, step163744⟩, True.intro⟩, step163745⟩, True.intro⟩, step163746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163747 : Forces 13 101 11 [4,1,0,0,9,0,7,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step347686 : Forces 13 101 13 [4,1,10,0,9,0,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step347687 : Forces 13 101 13 [4,1,10,12,9,0,7,0,3,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49325071e398a),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step403109 : Forces 13 101 14 [4,1,10,0,9,12,7,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403110 : Forces 13 101 14 [4,1,10,13,9,12,7,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step431710 : Forces 13 101 15 [4,1,10,0,9,12,7,13,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431711 : Forces 13 101 15 [4,1,10,14,9,12,7,13,3,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step431712 : Forces 13 101 15 [4,1,10,0,9,12,7,13,3,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step403111 : Forces 13 101 14 [4,1,10,0,9,12,7,13,3,0,6,2] [] Required := by
  refine splitGap ?_ step431710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403112 : Forces 13 101 14 [4,1,10,0,9,12,7,0,3,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step347688 : Forces 13 101 13 [4,1,10,0,9,12,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step403109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403111⟩, True.intro⟩, step403112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347689 : Forces 13 101 13 [4,1,10,0,9,0,7,12,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step347690 : Forces 13 101 13 [4,1,10,0,9,0,7,0,3,12,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step250834 : Forces 13 101 12 [4,1,10,0,9,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347687⟩, True.intro⟩, step347688⟩, True.intro⟩, step347689⟩, True.intro⟩, step347690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163748 : Forces 13 101 11 [4,1,10,0,9,0,7,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step250834
  decide +kernel

theorem step250835 : Forces 13 101 12 [4,1,0,10,9,0,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250836 : Forces 13 101 12 [4,1,11,10,9,0,7,0,3,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step347691 : Forces 13 101 13 [4,1,0,10,9,11,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347692 : Forces 13 101 13 [4,1,12,10,9,11,7,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step347693 : Forces 13 101 13 [4,1,0,10,9,11,7,12,3,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step347694 : Forces 13 101 13 [4,1,0,10,9,11,7,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step250837 : Forces 13 101 12 [4,1,0,10,9,11,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347693⟩, True.intro⟩, step347694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250838 : Forces 13 101 12 [4,1,0,10,9,0,7,11,3,0,6,2] [] Required := by
  refine priced 20 [(2,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x18c60e18c4),(1,p 0x318c)] ?_
  decide +kernel

theorem step250839 : Forces 13 101 12 [4,1,0,10,9,0,7,0,3,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step163749 : Forces 13 101 11 [4,1,0,10,9,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250836⟩, True.intro⟩, True.intro⟩, step250837⟩, True.intro⟩, step250838⟩, True.intro⟩, step250839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250840 : Forces 13 101 12 [4,1,0,0,9,10,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step403113 : Forces 13 101 14 [4,1,11,0,9,10,7,0,3,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431713 : Forces 13 101 15 [4,1,11,13,9,10,7,0,3,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step431714 : Forces 13 101 15 [4,1,11,13,9,10,7,14,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step431715 : Forces 13 101 15 [4,1,11,13,9,10,7,0,3,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step403114 : Forces 13 101 14 [4,1,11,13,9,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step431713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431714⟩, True.intro⟩, step431715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403115 : Forces 13 101 14 [4,1,11,0,9,10,7,13,3,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step403116 : Forces 13 101 14 [4,1,11,0,9,10,7,0,3,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step347695 : Forces 13 101 13 [4,1,11,0,9,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step403113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403115⟩, True.intro⟩, step403116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250841 : Forces 13 101 12 [4,1,11,0,9,10,7,0,3,0,6,2] [] Required := by
  refine advance 1 3 ?_ step347695
  decide +kernel

theorem step347696 : Forces 13 101 13 [4,1,0,11,9,10,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347697 : Forces 13 101 13 [4,1,12,11,9,10,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step347698 : Forces 13 101 13 [4,1,0,11,9,10,7,12,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step347699 : Forces 13 101 13 [4,1,0,11,9,10,7,0,3,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step250842 : Forces 13 101 12 [4,1,0,11,9,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347698⟩, True.intro⟩, step347699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250843 : Forces 13 101 12 [4,1,0,0,9,10,7,11,3,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38f2c518828c2)] ?_
  decide +kernel

theorem step250844 : Forces 13 101 12 [4,1,0,0,9,10,7,0,3,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step163750 : Forces 13 101 11 [4,1,0,0,9,10,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250841⟩, step250842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250843⟩, True.intro⟩, step250844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163751 : Forces 13 101 11 [4,1,0,0,9,0,7,10,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x631848e18c4)] ?_
  decide +kernel

theorem step163752 : Forces 13 101 11 [4,1,0,0,9,0,7,0,3,10,6,2] [] Required := by
  refine priced 8 [(1,p 0x4c941c78e628b24418818c2),(1,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97771 : Forces 13 101 10 [4,1,0,0,9,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step163747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163748⟩, step163749⟩, True.intro⟩, step163750⟩, True.intro⟩, step163751⟩, True.intro⟩, step163752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163753 : Forces 13 101 11 [4,1,0,0,0,9,7,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step163754 : Forces 13 101 11 [4,1,10,0,0,9,7,0,3,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x1931492a4a0e25061e68a41852082102),(769,p 0x193149264a0e25061e58841842082102),(1539,p 0x294a)] ?_
  decide +kernel

theorem step250845 : Forces 13 101 12 [4,1,0,10,0,9,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step250846 : Forces 13 101 12 [4,1,11,10,0,9,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step347700 : Forces 13 101 13 [4,1,0,10,11,9,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347701 : Forces 13 101 13 [4,1,12,10,11,9,7,0,3,0,6,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step347702 : Forces 13 101 13 [4,1,0,10,11,9,7,12,3,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520528e34618828c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step347703 : Forces 13 101 13 [4,1,0,10,11,9,7,0,3,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step250847 : Forces 13 101 12 [4,1,0,10,11,9,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347702⟩, True.intro⟩, step347703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250848 : Forces 13 101 12 [4,1,0,10,0,9,7,11,3,0,6,2] [] Required := by
  refine priced 10002 [(417,p 0x64c524629029472639482c518828c2),(625,p 0x32629229481e31482c518820c2),(208,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step250849 : Forces 13 101 12 [4,1,0,10,0,9,7,0,3,11,6,2] [] Required := by
  refine priced 10002 [(333,p 0x2e520e250622394824418820c2),(1334,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step163755 : Forces 13 101 11 [4,1,0,10,0,9,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250846⟩, True.intro⟩, step250847⟩, True.intro⟩, True.intro⟩, step250848⟩, True.intro⟩, step250849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250850 : Forces 13 101 12 [4,1,0,0,10,9,7,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250851 : Forces 13 101 12 [4,1,11,0,10,9,7,0,3,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step347704 : Forces 13 101 13 [4,1,0,11,10,9,7,0,3,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347705 : Forces 13 101 13 [4,1,12,11,10,9,7,0,3,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a),(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step347706 : Forces 13 101 13 [4,1,0,11,10,9,7,12,3,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step347707 : Forces 13 101 13 [4,1,0,11,10,9,7,0,3,12,6,2] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step250852 : Forces 13 101 12 [4,1,0,11,10,9,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step347704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347706⟩, True.intro⟩, step347707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250853 : Forces 13 101 12 [4,1,0,0,10,9,7,11,3,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x326292314814a38f2c518828c2)] ?_
  decide +kernel

theorem step250854 : Forces 13 101 12 [4,1,0,0,10,9,7,0,3,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step163756 : Forces 13 101 11 [4,1,0,0,10,9,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step250850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250851⟩, step250852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250853⟩, True.intro⟩, step250854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163757 : Forces 13 101 11 [4,1,0,0,0,9,7,10,3,0,6,2] [] Required := by
  refine priced 9999 [(588,p 0xc98a48c520528e4cf2c518828c2),(588,p 0x64c52452903cd24418820c2),(393,p 0x2c91c318818c2),(196,p 0x162108)] ?_
  decide +kernel

theorem step163758 : Forces 13 101 11 [4,1,0,0,0,9,7,0,3,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step97772 : Forces 13 101 10 [4,1,0,0,0,9,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step163753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163754⟩, step163755⟩, step163756⟩, True.intro⟩, True.intro⟩, step163757⟩, True.intro⟩, step163758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97773 : Forces 13 101 10 [4,1,0,0,0,0,7,9,3,0,6,2] [] Required := by
  refine priced 10001 [(625,p 0x326292314814a3934cf2c518828c2),(156,p 0x326292314814a39344d2c518820c2),(313,p 0x19314914a4133cb24418820c2),(625,p 0x69648e18c4)] ?_
  decide +kernel

theorem step97774 : Forces 13 101 10 [4,1,0,0,0,0,7,0,3,9,6,2] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step47771 : Forces 13 101 9 [4,1,0,0,0,0,7,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step97768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97769⟩, step97770⟩, step97771⟩, step97772⟩, True.intro⟩, step97773⟩, True.intro⟩, step97774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20854 : Forces 13 101 8 [4,1,0,0,0,0,7,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47771
  decide +kernel

theorem step20855 : Forces 13 101 8 [4,1,0,0,0,0,0,7,3,0,6,2] [] Required := by
  refine priced 10000 [(270,p 0x64c52462905534cf2c518828c2),(271,p 0x64c52462904d344f2c518828c2),(270,p 0x64c52462904d344d2c518820c2),(270,p 0x64c52462904d33cd2c518820c2),(270,p 0x44d2c91c318818c2)] ?_
  decide +kernel

theorem step20856 : Forces 13 101 8 [4,1,0,0,0,0,0,0,3,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x194d344f2c518828c2),(1,p 0x134d13cd24418820c2),(1,p 0x1344f34b1c318818c2)] ?_
  decide +kernel

theorem step1114 : Forces 13 101 5 [0,1,4,0,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 10002 [(204,p 0x32c98a4994d34cd18830a4109),(204,p 0x32c98a4974d34cd18830a4109),(204,p 0x32c98a4974d33cd14830a4109),(102,p 0x32c98a4934d33cb14830a4109),(102,p 0x32c98a4934d13cb14830a4109),(102,p 0x32c98a4934d13cb1483084109),(306,p 0x32c98a4934cf3cb1483084109),(205,p 0x32c98a4934cf3cb1083084107),(204,p 0xc5ac99e78c5287),(204,p 0x2d6b0c6303),(3469,p 0x3)] ?_
  decide +kernel

theorem step1115 : Forces 13 101 5 [0,1,0,4,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a4994d344729058a310b),(666,p 0x32c98a4934d13c62904883109),(4000,p 0x3)] ?_
  decide +kernel

theorem step1116 : Forces 13 101 5 [0,1,0,0,4,0,0,0,3,0,0,2] [] Required := by
  refine priced 10003 [(536,p 0x32c98a49955324c51e68c310b),(357,p 0x32c98a4954d11cc51a58a3109),(357,p 0x32c98a4934cf1cc5163863107),(60,p 0x18b58739c3863107),(119,p 0x316b0e7385)] ?_
  decide +kernel

theorem step1117 : Forces 13 101 5 [0,1,0,0,0,4,0,0,3,0,0,2] [] Required := by
  refine priced 10002 [(448,p 0x32c98a49954939899e68c310b),(74,p 0x32c98a4994c939879a4883109),(75,p 0x32c98a4954c939879a4883109),(522,p 0x32c98a4934c839879a4883109),(75,p 0x32c98a4934c839879a4883107),(37,p 0x32c96a4933c73986923863107),(187,p 0x32b94a4933c73986923863107),(1045,p 0x16b585)] ?_
  decide +kernel

theorem step1118 : Forces 13 101 5 [0,1,0,0,0,0,4,0,3,0,0,2] [] Required := by
  refine priced 10001 [(138,p 0x32c98a49931072a9a278e310d),(45,p 0x32c98a4992d072699e58a310b),(413,p 0x32c98a49529072689e58a310b),(276,p 0x32c98a4932507267964883109),(458,p 0x32c98a49325071e7964883107),(92,p 0x316b0a5285),(573,p 0x18b585)] ?_
  decide +kernel

theorem step1119 : Forces 13 101 5 [0,1,0,0,0,0,0,4,3,0,0,2] [] Required := by
  refine priced 10001 [(435,p 0x32c98a48c520aa699e68c310b),(217,p 0x32c98a48a5209a679a58a3109),(218,p 0x32c98a48a5209a679a4883109),(434,p 0x1964c52499e7964883107),(1305,p 0x16b585),(2174,p 0x3)] ?_
  decide +kernel

theorem step1120 : Forces 13 101 5 [0,1,0,0,0,0,0,0,3,4,0,2] [] Required := by
  refine priced 10001 [(435,p 0x3262d4316932aa699e68c310b),(217,p 0x3262d431692a9a679a58a3109),(218,p 0x3262d431692a9a679a4883109),(434,p 0x3262d431692699e7964883107),(1305,p 0x16b585),(2174,p 0x3)] ?_
  decide +kernel

theorem step3529 : Forces 13 101 6 [0,1,0,0,0,0,0,0,3,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x193149329a689e58a310b),(1,p 0x193149269a279a4883109),(1,p 0x314a2689e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step3530 : Forces 13 101 6 [5,1,0,0,0,0,0,0,3,0,4,2] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step3531 : Forces 13 101 6 [0,1,5,0,0,0,0,0,3,0,4,2] [] Required := by
  refine collision 1 3 10 12 6 ?_
  decide +kernel

theorem step3532 : Forces 13 101 6 [0,1,0,5,0,0,0,0,3,0,4,2] [] Required := by
  refine priced 10002 [(471,p 0xc98a4995d344829068a310b),(117,p 0xc98a4974d13c729058a3109),(118,p 0xc98a4934d13c72905883109),(118,p 0xc98a4934d13c62904883109),(117,p 0xc98a4934513c62904883109),(353,p 0xc96a4934513462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step3533 : Forces 13 101 6 [0,1,0,0,5,0,0,0,3,0,4,2] [] Required := by
  refine priced 10002 [(247,p 0xc98a49965324c51e68c310d),(123,p 0xc98a4994d324c51e68c310d),(247,p 0xc98a4994d324c51e68a310b),(618,p 0xc98a4934cf1cc5165863107),(4197,p 0x3)] ?_
  decide +kernel

theorem step3534 : Forces 13 101 6 [0,1,0,0,0,5,0,0,3,0,4,2] [] Required := by
  refine priced 10002 [(441,p 0xc98a4994c939899e68c3109),(147,p 0xc98a4994c939879a4883109),(687,p 0xc98a4934c839879a4883109),(49,p 0xc98a4933c739879a3863107),(147,p 0x1529492678e73062943863107),(3823,p 0x3)] ?_
  decide +kernel

theorem step3535 : Forces 13 101 6 [0,1,0,0,0,0,5,0,3,0,4,2] [] Required := by
  refine priced 10001 [(435,p 0xc98a49929072699e68c310b),(217,p 0xc98a49525072679a58a3109),(218,p 0xc98a49525072679a4883109),(434,p 0xc98a49325071e7964883107),(1305,p 0x5),(2174,p 0x3)] ?_
  decide +kernel

theorem step3536 : Forces 13 101 6 [0,1,0,0,0,0,0,5,3,0,4,2] [] Required := by
  refine priced 10001 [(435,p 0xc98a48c520aa699e68c310b),(217,p 0xc98a48a5209a679a58a3109),(218,p 0xc98a48a5209a679a4883109),(434,p 0x64c52499e7964883107),(1305,p 0x5),(2174,p 0x3)] ?_
  decide +kernel

theorem step3537 : Forces 13 101 6 [0,1,0,0,0,0,0,0,3,5,4,2] [] Required := by
  refine priced 18 [(1,p 0x329a689e58a310b),(1,p 0x269a279a4883109),(1,p 0x2689e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step1121 : Forces 13 101 5 [0,1,0,0,0,0,0,0,3,0,4,2] [] Required := by
  refine splitGap ?_ step3529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step3530⟩, True.intro⟩, step3531⟩, step3532⟩, step3533⟩, step3534⟩, step3535⟩, step3536⟩, True.intro⟩, step3537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1122 : Forces 13 101 5 [0,1,0,0,0,0,0,0,0,3,0,2] [4] Required := by
  refine priced 18 [(1,p 0x64c5a8cb29a689e58a310b),(1,p 0x64c5a8ca69a279a4883109),(1,p 0x64c5a89a689e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step9277 : Forces 13 101 7 [4,1,0,0,0,0,0,0,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x3262d46594d344f2c518828c2),(1,p 0x3262d46534d13cd24418820c2),(1,p 0x3262d44d344f34b1c318818c2)] ?_
  decide +kernel

theorem step9278 : Forces 13 101 7 [4,1,6,0,0,0,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(161,p 0x19316a32caa9a268c41862082902),(323,p 0x19316a32aa689e68a41852082102),(484,p 0x19316a32aa689e58a41852082102),(645,p 0xc98b5154d13cd24420c2104),(322,p 0x19316a2a89e79a2108),(1130,p 0x2279a294a)] ?_
  decide +kernel

end Pure13L101
