import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35524 : Forces 13 101 9 [1,4,0,0,3,0,6,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135451 : Forces 13 101 11 [1,4,8,0,3,0,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step135452 : Forces 13 101 11 [1,4,8,10,3,0,6,0,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step135453 : Forces 13 101 11 [1,4,8,0,3,10,6,0,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step212060 : Forces 13 101 12 [1,4,8,0,3,0,6,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step212061 : Forces 13 101 12 [1,4,8,11,3,0,6,10,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step212062 : Forces 13 101 12 [1,4,8,0,3,11,6,10,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x6532528162906),(1,p 0x2a4a52),(1,p 0x4a52)] ?_
  decide +kernel

theorem step418631 : Forces 13 101 15 [1,4,8,0,3,0,6,10,11,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418632 : Forces 13 101 15 [1,4,8,14,3,0,6,10,11,0,7,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step438639 : Forces 13 101 16 [1,4,8,0,3,14,6,10,11,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438640 : Forces 13 101 16 [1,4,8,15,3,14,6,10,11,0,7,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step438641 : Forces 13 101 16 [1,4,8,0,3,14,6,10,11,15,7,2] [] Required := by
  refine collision 4 8 8 11 33 ?_
  decide +kernel

theorem step418633 : Forces 13 101 15 [1,4,8,0,3,14,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step438639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418634 : Forces 13 101 15 [1,4,8,0,3,0,6,10,11,14,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step377763 : Forces 13 101 14 [1,4,8,0,3,0,6,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step418631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418632⟩, True.intro⟩, step418633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304666 : Forces 13 101 13 [1,4,8,0,3,0,6,10,11,0,7,2] [] Required := by
  refine advance 0 3 ?_ step377763
  decide +kernel

theorem step212063 : Forces 13 101 12 [1,4,8,0,3,0,6,10,11,0,7,2] [] Required := by
  refine advance 1 3 ?_ step304666
  decide +kernel

theorem step418635 : Forces 13 101 15 [1,4,8,0,3,0,6,10,0,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step418636 : Forces 13 101 15 [1,4,8,14,3,0,6,10,0,11,7,2] [] Required := by
  refine priced 10 [(1,p 0x324a50252722398a),(1,p 0x2a4a50252722398a)] ?_
  decide +kernel

theorem step418637 : Forces 13 101 15 [1,4,8,0,3,14,6,10,0,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step438642 : Forces 13 101 16 [1,4,8,0,3,0,6,10,14,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438643 : Forces 13 101 16 [1,4,8,15,3,0,6,10,14,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step438644 : Forces 13 101 16 [1,4,8,0,3,15,6,10,14,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step418638 : Forces 13 101 15 [1,4,8,0,3,0,6,10,14,11,7,2] [] Required := by
  refine splitGap ?_ step438642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438643⟩, True.intro⟩, step438644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377764 : Forces 13 101 14 [1,4,8,0,3,0,6,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step418635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418636⟩, True.intro⟩, step418637⟩, True.intro⟩, True.intro⟩, step418638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304667 : Forces 13 101 13 [1,4,8,0,3,0,6,10,0,11,7,2] [] Required := by
  refine advance 0 3 ?_ step377764
  decide +kernel

theorem step212064 : Forces 13 101 12 [1,4,8,0,3,0,6,10,0,11,7,2] [] Required := by
  refine advance 1 3 ?_ step304667
  decide +kernel

theorem step135454 : Forces 13 101 11 [1,4,8,0,3,0,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step212060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212061⟩, True.intro⟩, step212062⟩, True.intro⟩, True.intro⟩, step212063⟩, step212064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212065 : Forces 13 101 12 [1,4,8,0,3,0,6,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212066 : Forces 13 101 12 [1,4,8,11,3,0,6,0,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step212067 : Forces 13 101 12 [1,4,8,0,3,11,6,0,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step418639 : Forces 13 101 15 [1,4,8,0,3,0,6,11,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418640 : Forces 13 101 15 [1,4,8,14,3,0,6,11,10,0,7,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step418641 : Forces 13 101 15 [1,4,8,0,3,14,6,11,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step418642 : Forces 13 101 15 [1,4,8,0,3,0,6,11,10,14,7,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step377765 : Forces 13 101 14 [1,4,8,0,3,0,6,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step418639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418640⟩, True.intro⟩, step418641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304668 : Forces 13 101 13 [1,4,8,0,3,0,6,11,10,0,7,2] [] Required := by
  refine advance 0 3 ?_ step377765
  decide +kernel

theorem step212068 : Forces 13 101 12 [1,4,8,0,3,0,6,11,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step304668
  decide +kernel

theorem step418643 : Forces 13 101 15 [1,4,8,0,3,0,6,0,10,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step418644 : Forces 13 101 15 [1,4,8,14,3,0,6,0,10,11,7,2] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step418645 : Forces 13 101 15 [1,4,8,0,3,14,6,0,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step418646 : Forces 13 101 15 [1,4,8,0,3,0,6,14,10,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step377766 : Forces 13 101 14 [1,4,8,0,3,0,6,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step418643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418644⟩, True.intro⟩, step418645⟩, True.intro⟩, step418646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304669 : Forces 13 101 13 [1,4,8,0,3,0,6,0,10,11,7,2] [] Required := by
  refine advance 0 3 ?_ step377766
  decide +kernel

theorem step212069 : Forces 13 101 12 [1,4,8,0,3,0,6,0,10,11,7,2] [] Required := by
  refine advance 1 3 ?_ step304669
  decide +kernel

theorem step135455 : Forces 13 101 11 [1,4,8,0,3,0,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step212065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212066⟩, True.intro⟩, step212067⟩, True.intro⟩, step212068⟩, True.intro⟩, step212069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212070 : Forces 13 101 12 [1,4,8,0,3,0,6,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step212071 : Forces 13 101 12 [1,4,8,11,3,0,6,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step212072 : Forces 13 101 12 [1,4,8,0,3,11,6,0,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step212073 : Forces 13 101 12 [1,4,8,0,3,0,6,11,0,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step418647 : Forces 13 101 15 [1,4,8,0,3,0,6,0,11,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step418648 : Forces 13 101 15 [1,4,8,14,3,0,6,0,11,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step418649 : Forces 13 101 15 [1,4,8,0,3,14,6,0,11,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step438645 : Forces 13 101 16 [1,4,8,0,3,0,6,14,11,10,7,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438646 : Forces 13 101 16 [1,4,8,15,3,0,6,14,11,10,7,2] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step438647 : Forces 13 101 16 [1,4,8,0,3,15,6,14,11,10,7,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step418650 : Forces 13 101 15 [1,4,8,0,3,0,6,14,11,10,7,2] [] Required := by
  refine splitGap ?_ step438645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438646⟩, True.intro⟩, step438647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377767 : Forces 13 101 14 [1,4,8,0,3,0,6,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step418647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418648⟩, True.intro⟩, step418649⟩, True.intro⟩, step418650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304670 : Forces 13 101 13 [1,4,8,0,3,0,6,0,11,10,7,2] [] Required := by
  refine advance 0 3 ?_ step377767
  decide +kernel

theorem step212074 : Forces 13 101 12 [1,4,8,0,3,0,6,0,11,10,7,2] [] Required := by
  refine advance 1 3 ?_ step304670
  decide +kernel

theorem step135456 : Forces 13 101 11 [1,4,8,0,3,0,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step212070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212071⟩, True.intro⟩, step212072⟩, True.intro⟩, step212073⟩, step212074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75525 : Forces 13 101 10 [1,4,8,0,3,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step135451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135452⟩, True.intro⟩, step135453⟩, True.intro⟩, step135454⟩, step135455⟩, step135456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35525 : Forces 13 101 9 [1,4,8,0,3,0,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75525
  decide +kernel

theorem step135457 : Forces 13 101 11 [1,4,0,8,3,0,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step135458 : Forces 13 101 11 [1,4,10,8,3,0,6,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step135459 : Forces 13 101 11 [1,4,0,8,3,10,6,0,0,0,7,2] [] Required := by
  refine priced 16 [(1,p 0x19655250710830841442082c518828c2),(1,p 0x6594c941c420c2c418820c2),(3,p 0xaa64210)] ?_
  decide +kernel

theorem step304671 : Forces 13 101 13 [1,4,0,8,3,0,6,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step304672 : Forces 13 101 13 [1,4,12,8,3,0,6,10,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step304673 : Forces 13 101 13 [1,4,0,8,3,12,6,10,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x1964a4a04a4e2c518828c2),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step377768 : Forces 13 101 14 [1,4,0,8,3,0,6,10,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step377769 : Forces 13 101 14 [1,4,13,8,3,0,6,10,12,0,7,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step377770 : Forces 13 101 14 [1,4,0,8,3,13,6,10,12,0,7,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step377771 : Forces 13 101 14 [1,4,0,8,3,0,6,10,12,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step304674 : Forces 13 101 13 [1,4,0,8,3,0,6,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step377768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377769⟩, True.intro⟩, True.intro⟩, step377770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377772 : Forces 13 101 14 [1,4,0,8,3,0,6,10,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step377773 : Forces 13 101 14 [1,4,13,8,3,0,6,10,0,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step377774 : Forces 13 101 14 [1,4,0,8,3,13,6,10,0,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step418651 : Forces 13 101 15 [1,4,0,8,3,0,6,10,13,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418652 : Forces 13 101 15 [1,4,14,8,3,0,6,10,13,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step418653 : Forces 13 101 15 [1,4,0,8,3,14,6,10,13,12,7,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step377775 : Forces 13 101 14 [1,4,0,8,3,0,6,10,13,12,7,2] [] Required := by
  refine splitGap ?_ step418651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418652⟩, True.intro⟩, True.intro⟩, step418653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304675 : Forces 13 101 13 [1,4,0,8,3,0,6,10,0,12,7,2] [] Required := by
  refine splitGap ?_ step377772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377773⟩, True.intro⟩, True.intro⟩, step377774⟩, True.intro⟩, True.intro⟩, step377775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212075 : Forces 13 101 12 [1,4,0,8,3,0,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step304671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304672⟩, True.intro⟩, True.intro⟩, step304673⟩, True.intro⟩, True.intro⟩, step304674⟩, step304675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135460 : Forces 13 101 11 [1,4,0,8,3,0,6,10,0,0,7,2] [] Required := by
  refine advance 3 5 ?_ step212075
  decide +kernel

theorem step304676 : Forces 13 101 13 [1,4,0,8,3,0,6,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304677 : Forces 13 101 13 [1,4,12,8,3,0,6,0,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step377776 : Forces 13 101 14 [1,4,0,8,3,12,6,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377777 : Forces 13 101 14 [1,4,13,8,3,12,6,0,10,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step377778 : Forces 13 101 14 [1,4,0,8,3,12,6,13,10,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step377779 : Forces 13 101 14 [1,4,0,8,3,12,6,0,10,13,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step304678 : Forces 13 101 13 [1,4,0,8,3,12,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step377776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377778⟩, True.intro⟩, step377779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377780 : Forces 13 101 14 [1,4,0,8,3,0,6,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step377781 : Forces 13 101 14 [1,4,13,8,3,0,6,12,10,0,7,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step377782 : Forces 13 101 14 [1,4,0,8,3,13,6,12,10,0,7,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step377783 : Forces 13 101 14 [1,4,0,8,3,0,6,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step304679 : Forces 13 101 13 [1,4,0,8,3,0,6,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step377780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377781⟩, True.intro⟩, True.intro⟩, step377782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377784 : Forces 13 101 14 [1,4,0,8,3,0,6,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step377785 : Forces 13 101 14 [1,4,13,8,3,0,6,0,10,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step377786 : Forces 13 101 14 [1,4,0,8,3,13,6,0,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step377787 : Forces 13 101 14 [1,4,0,8,3,0,6,13,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step304680 : Forces 13 101 13 [1,4,0,8,3,0,6,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step377784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377785⟩, True.intro⟩, True.intro⟩, step377786⟩, True.intro⟩, step377787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212076 : Forces 13 101 12 [1,4,0,8,3,0,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step304676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304677⟩, True.intro⟩, True.intro⟩, step304678⟩, True.intro⟩, step304679⟩, True.intro⟩, step304680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135461 : Forces 13 101 11 [1,4,0,8,3,0,6,0,10,0,7,2] [] Required := by
  refine advance 3 5 ?_ step212076
  decide +kernel

theorem step304681 : Forces 13 101 13 [1,4,0,8,3,0,6,0,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304682 : Forces 13 101 13 [1,4,12,8,3,0,6,0,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step377788 : Forces 13 101 14 [1,4,0,8,3,12,6,0,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step377789 : Forces 13 101 14 [1,4,13,8,3,12,6,0,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step377790 : Forces 13 101 14 [1,4,0,8,3,12,6,13,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step377791 : Forces 13 101 14 [1,4,0,8,3,12,6,0,13,10,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step304683 : Forces 13 101 13 [1,4,0,8,3,12,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step377788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377790⟩, step377791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377792 : Forces 13 101 14 [1,4,0,8,3,0,6,12,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step377793 : Forces 13 101 14 [1,4,13,8,3,0,6,12,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step377794 : Forces 13 101 14 [1,4,0,8,3,13,6,12,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step418654 : Forces 13 101 15 [1,4,0,8,3,0,6,12,13,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418655 : Forces 13 101 15 [1,4,14,8,3,0,6,12,13,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418656 : Forces 13 101 15 [1,4,0,8,3,14,6,12,13,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step377795 : Forces 13 101 14 [1,4,0,8,3,0,6,12,13,10,7,2] [] Required := by
  refine splitGap ?_ step418654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418655⟩, True.intro⟩, True.intro⟩, step418656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304684 : Forces 13 101 13 [1,4,0,8,3,0,6,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step377792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377793⟩, True.intro⟩, True.intro⟩, step377794⟩, True.intro⟩, True.intro⟩, step377795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377796 : Forces 13 101 14 [1,4,0,8,3,0,6,0,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step377797 : Forces 13 101 14 [1,4,13,8,3,0,6,0,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step377798 : Forces 13 101 14 [1,4,0,8,3,13,6,0,12,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step377799 : Forces 13 101 14 [1,4,0,8,3,0,6,13,12,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step304685 : Forces 13 101 13 [1,4,0,8,3,0,6,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step377796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377797⟩, True.intro⟩, True.intro⟩, step377798⟩, True.intro⟩, step377799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212077 : Forces 13 101 12 [1,4,0,8,3,0,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step304681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304682⟩, True.intro⟩, True.intro⟩, step304683⟩, True.intro⟩, step304684⟩, step304685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135462 : Forces 13 101 11 [1,4,0,8,3,0,6,0,0,10,7,2] [] Required := by
  refine advance 3 5 ?_ step212077
  decide +kernel

theorem step75526 : Forces 13 101 10 [1,4,0,8,3,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step135457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135458⟩, True.intro⟩, True.intro⟩, step135459⟩, True.intro⟩, step135460⟩, step135461⟩, step135462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35526 : Forces 13 101 9 [1,4,0,8,3,0,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75526
  decide +kernel

theorem step135463 : Forces 13 101 11 [1,4,0,0,3,8,6,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step135464 : Forces 13 101 11 [1,4,10,0,3,8,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step135465 : Forces 13 101 11 [1,4,0,10,3,8,6,0,0,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0xcb29928388418420a2c418820c2),(1428,p 0xaa64210)] ?_
  decide +kernel

theorem step135466 : Forces 13 101 11 [1,4,0,0,3,8,6,10,0,0,7,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0524e25261292913c618830c2),(1072,p 0x655252812938d1c318818c2),(714,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step304686 : Forces 13 101 13 [1,4,0,0,3,8,6,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step304687 : Forces 13 101 13 [1,4,12,0,3,8,6,0,10,0,7,2] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step377800 : Forces 13 101 14 [1,4,0,12,3,8,6,0,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377801 : Forces 13 101 14 [1,4,13,12,3,8,6,0,10,0,7,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step377802 : Forces 13 101 14 [1,4,0,12,3,8,6,13,10,0,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step377803 : Forces 13 101 14 [1,4,0,12,3,8,6,0,10,13,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step304688 : Forces 13 101 13 [1,4,0,12,3,8,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step377800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377802⟩, True.intro⟩, step377803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377804 : Forces 13 101 14 [1,4,0,0,3,8,6,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step377805 : Forces 13 101 14 [1,4,13,0,3,8,6,12,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step377806 : Forces 13 101 14 [1,4,0,13,3,8,6,12,10,0,7,2] [] Required := by
  refine priced 10005 [(667,p 0x326292314818a38a518528a3c718838c2),(666,p 0x5294)] ?_
  decide +kernel

theorem step377807 : Forces 13 101 14 [1,4,0,0,3,8,6,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step304689 : Forces 13 101 13 [1,4,0,0,3,8,6,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step377804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377805⟩, step377806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377808 : Forces 13 101 14 [1,4,0,0,3,8,6,0,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step377809 : Forces 13 101 14 [1,4,13,0,3,8,6,0,10,12,7,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step438648 : Forces 13 101 16 [1,4,0,13,3,8,6,0,10,12,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step438649 : Forces 13 101 16 [1,4,15,13,3,8,6,0,10,12,7,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step438650 : Forces 13 101 16 [1,4,0,13,3,8,6,15,10,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step418657 : Forces 13 101 15 [1,4,0,13,3,8,6,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step438648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377810 : Forces 13 101 14 [1,4,0,13,3,8,6,0,10,12,7,2] [] Required := by
  refine advance 5 7 ?_ step418657
  decide +kernel

theorem step377811 : Forces 13 101 14 [1,4,0,0,3,8,6,13,10,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step304690 : Forces 13 101 13 [1,4,0,0,3,8,6,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step377808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377809⟩, step377810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212078 : Forces 13 101 12 [1,4,0,0,3,8,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step304686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304687⟩, step304688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304689⟩, True.intro⟩, step304690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135467 : Forces 13 101 11 [1,4,0,0,3,8,6,0,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step212078
  decide +kernel

theorem step135468 : Forces 13 101 11 [1,4,0,0,3,8,6,0,0,10,7,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step75527 : Forces 13 101 10 [1,4,0,0,3,8,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step135463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135464⟩, step135465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135466⟩, step135467⟩, step135468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35527 : Forces 13 101 9 [1,4,0,0,3,8,6,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75527
  decide +kernel

theorem step135469 : Forces 13 101 11 [1,4,0,0,3,0,6,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step135470 : Forces 13 101 11 [1,4,10,0,3,0,6,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step212079 : Forces 13 101 12 [1,4,0,10,3,0,6,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step212080 : Forces 13 101 12 [1,4,11,10,3,0,6,8,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step212081 : Forces 13 101 12 [1,4,0,10,3,11,6,8,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step304691 : Forces 13 101 13 [1,4,0,10,3,0,6,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304692 : Forces 13 101 13 [1,4,12,10,3,0,6,8,11,0,7,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step304693 : Forces 13 101 13 [1,4,0,10,3,12,6,8,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304694 : Forces 13 101 13 [1,4,0,10,3,0,6,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step212082 : Forces 13 101 12 [1,4,0,10,3,0,6,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step304691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304692⟩, True.intro⟩, True.intro⟩, step304693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304695 : Forces 13 101 13 [1,4,0,10,3,0,6,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step304696 : Forces 13 101 13 [1,4,12,10,3,0,6,8,0,11,7,2] [] Required := by
  refine priced 10003 [(714,p 0x64a4a04a4e4483143988),(715,p 0x64a4a04a4e4473143188)] ?_
  decide +kernel

theorem step304697 : Forces 13 101 13 [1,4,0,10,3,12,6,8,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step304698 : Forces 13 101 13 [1,4,0,10,3,0,6,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step212083 : Forces 13 101 12 [1,4,0,10,3,0,6,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step304695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304696⟩, True.intro⟩, True.intro⟩, step304697⟩, True.intro⟩, True.intro⟩, step304698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135471 : Forces 13 101 11 [1,4,0,10,3,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step212079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212080⟩, True.intro⟩, True.intro⟩, step212081⟩, True.intro⟩, True.intro⟩, step212082⟩, step212083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212084 : Forces 13 101 12 [1,4,0,0,3,10,6,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step212085 : Forces 13 101 12 [1,4,11,0,3,10,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step212086 : Forces 13 101 12 [1,4,0,11,3,10,6,8,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step212087 : Forces 13 101 12 [1,4,0,0,3,10,6,8,11,0,7,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step212088 : Forces 13 101 12 [1,4,0,0,3,10,6,8,0,11,7,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step135472 : Forces 13 101 11 [1,4,0,0,3,10,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step212084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212085⟩, step212086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212087⟩, step212088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212089 : Forces 13 101 12 [1,4,0,0,3,0,6,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step304699 : Forces 13 101 13 [1,4,11,0,3,0,6,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step304700 : Forces 13 101 13 [1,4,11,12,3,0,6,8,10,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step304701 : Forces 13 101 13 [1,4,11,0,3,12,6,8,10,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step377812 : Forces 13 101 14 [1,4,11,0,3,0,6,8,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step377813 : Forces 13 101 14 [1,4,11,13,3,0,6,8,10,12,7,2] [] Required := by
  refine collision 1 5 8 12 31 ?_
  decide +kernel

theorem step377814 : Forces 13 101 14 [1,4,11,0,3,13,6,8,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step304702 : Forces 13 101 13 [1,4,11,0,3,0,6,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step377812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377813⟩, True.intro⟩, step377814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212090 : Forces 13 101 12 [1,4,11,0,3,0,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step304699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304700⟩, True.intro⟩, step304701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212091 : Forces 13 101 12 [1,4,0,11,3,0,6,8,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step212092 : Forces 13 101 12 [1,4,0,0,3,11,6,8,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step212093 : Forces 13 101 12 [1,4,0,0,3,0,6,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step135473 : Forces 13 101 11 [1,4,0,0,3,0,6,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step212089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212090⟩, step212091⟩, True.intro⟩, step212092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212094 : Forces 13 101 12 [1,4,0,0,3,0,6,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step304703 : Forces 13 101 13 [1,4,11,0,3,0,6,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step304704 : Forces 13 101 13 [1,4,11,12,3,0,6,8,0,10,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step304705 : Forces 13 101 13 [1,4,11,0,3,12,6,8,0,10,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step377815 : Forces 13 101 14 [1,4,11,0,3,0,6,8,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step377816 : Forces 13 101 14 [1,4,11,13,3,0,6,8,12,10,7,2] [] Required := by
  refine collision 1 5 8 12 31 ?_
  decide +kernel

theorem step377817 : Forces 13 101 14 [1,4,11,0,3,13,6,8,12,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step304706 : Forces 13 101 13 [1,4,11,0,3,0,6,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step377815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377816⟩, True.intro⟩, step377817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212095 : Forces 13 101 12 [1,4,11,0,3,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step304703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304704⟩, True.intro⟩, step304705⟩, True.intro⟩, True.intro⟩, step304706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212096 : Forces 13 101 12 [1,4,0,11,3,0,6,8,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step212097 : Forces 13 101 12 [1,4,0,0,3,11,6,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step212098 : Forces 13 101 12 [1,4,0,0,3,0,6,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step135474 : Forces 13 101 11 [1,4,0,0,3,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step212094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212095⟩, step212096⟩, True.intro⟩, step212097⟩, True.intro⟩, True.intro⟩, step212098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75528 : Forces 13 101 10 [1,4,0,0,3,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step135469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135470⟩, step135471⟩, True.intro⟩, step135472⟩, True.intro⟩, True.intro⟩, step135473⟩, step135474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35528 : Forces 13 101 9 [1,4,0,0,3,0,6,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75528
  decide +kernel

theorem step135475 : Forces 13 101 11 [1,4,0,0,3,0,6,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212099 : Forces 13 101 12 [1,4,10,0,3,0,6,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212100 : Forces 13 101 12 [1,4,10,11,3,0,6,0,8,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step212101 : Forces 13 101 12 [1,4,10,0,3,11,6,0,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step304707 : Forces 13 101 13 [1,4,10,0,3,0,6,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step304708 : Forces 13 101 13 [1,4,10,12,3,0,6,11,8,0,7,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step304709 : Forces 13 101 13 [1,4,10,0,3,12,6,11,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step304710 : Forces 13 101 13 [1,4,10,0,3,0,6,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step212102 : Forces 13 101 12 [1,4,10,0,3,0,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step304707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304708⟩, True.intro⟩, step304709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304711 : Forces 13 101 13 [1,4,10,0,3,0,6,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step304712 : Forces 13 101 13 [1,4,10,12,3,0,6,0,8,11,7,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step304713 : Forces 13 101 13 [1,4,10,0,3,12,6,0,8,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step304714 : Forces 13 101 13 [1,4,10,0,3,0,6,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step212103 : Forces 13 101 12 [1,4,10,0,3,0,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step304711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304712⟩, True.intro⟩, step304713⟩, True.intro⟩, step304714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135476 : Forces 13 101 11 [1,4,10,0,3,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step212099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212100⟩, True.intro⟩, step212101⟩, True.intro⟩, step212102⟩, True.intro⟩, step212103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212104 : Forces 13 101 12 [1,4,0,10,3,0,6,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step212105 : Forces 13 101 12 [1,4,11,10,3,0,6,0,8,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step304715 : Forces 13 101 13 [1,4,0,10,3,11,6,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304716 : Forces 13 101 13 [1,4,12,10,3,11,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step304717 : Forces 13 101 13 [1,4,0,10,3,11,6,12,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step304718 : Forces 13 101 13 [1,4,0,10,3,11,6,0,8,12,7,2] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step212106 : Forces 13 101 12 [1,4,0,10,3,11,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step304715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304717⟩, True.intro⟩, step304718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304719 : Forces 13 101 13 [1,4,0,10,3,0,6,11,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304720 : Forces 13 101 13 [1,4,12,10,3,0,6,11,8,0,7,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step304721 : Forces 13 101 13 [1,4,0,10,3,12,6,11,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step304722 : Forces 13 101 13 [1,4,0,10,3,0,6,11,8,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step212107 : Forces 13 101 12 [1,4,0,10,3,0,6,11,8,0,7,2] [] Required := by
  refine splitGap ?_ step304719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304720⟩, True.intro⟩, True.intro⟩, step304721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304723 : Forces 13 101 13 [1,4,0,10,3,0,6,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304724 : Forces 13 101 13 [1,4,12,10,3,0,6,0,8,11,7,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step304725 : Forces 13 101 13 [1,4,0,10,3,12,6,0,8,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step304726 : Forces 13 101 13 [1,4,0,10,3,0,6,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step212108 : Forces 13 101 12 [1,4,0,10,3,0,6,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step304723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304724⟩, True.intro⟩, True.intro⟩, step304725⟩, True.intro⟩, step304726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135477 : Forces 13 101 11 [1,4,0,10,3,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step212104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212105⟩, True.intro⟩, True.intro⟩, step212106⟩, True.intro⟩, step212107⟩, True.intro⟩, step212108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212109 : Forces 13 101 12 [1,4,0,0,3,10,6,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step212110 : Forces 13 101 12 [1,4,11,0,3,10,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step304727 : Forces 13 101 13 [1,4,0,11,3,10,6,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step304728 : Forces 13 101 13 [1,4,12,11,3,10,6,0,8,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step304729 : Forces 13 101 13 [1,4,0,11,3,10,6,12,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step304730 : Forces 13 101 13 [1,4,0,11,3,10,6,0,8,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step212111 : Forces 13 101 12 [1,4,0,11,3,10,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step304727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304729⟩, True.intro⟩, step304730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212112 : Forces 13 101 12 [1,4,0,0,3,10,6,11,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step212113 : Forces 13 101 12 [1,4,0,0,3,10,6,0,8,11,7,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step135478 : Forces 13 101 11 [1,4,0,0,3,10,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step212109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212110⟩, step212111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212112⟩, True.intro⟩, step212113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212114 : Forces 13 101 12 [1,4,0,0,3,0,6,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step212115 : Forces 13 101 12 [1,4,11,0,3,0,6,10,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step304731 : Forces 13 101 13 [1,4,0,11,3,0,6,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step304732 : Forces 13 101 13 [1,4,12,11,3,0,6,10,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step304733 : Forces 13 101 13 [1,4,0,11,3,12,6,10,8,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step304734 : Forces 13 101 13 [1,4,0,11,3,0,6,10,8,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step212116 : Forces 13 101 12 [1,4,0,11,3,0,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step304731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304732⟩, True.intro⟩, True.intro⟩, step304733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304735 : Forces 13 101 13 [1,4,0,0,3,11,6,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step304736 : Forces 13 101 13 [1,4,12,0,3,11,6,10,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step304737 : Forces 13 101 13 [1,4,0,12,3,11,6,10,8,0,7,2] [] Required := by
  refine priced 5001 [(59,p 0xc98a48c520628e3c618830c2),(237,p 0xc98a48c520628e34518828c2),(207,p 0x64c52452902c518828c2)] ?_
  decide +kernel

theorem step304738 : Forces 13 101 13 [1,4,0,0,3,11,6,10,8,12,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step212117 : Forces 13 101 12 [1,4,0,0,3,11,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step304735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304736⟩, step304737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212118 : Forces 13 101 12 [1,4,0,0,3,0,6,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step135479 : Forces 13 101 11 [1,4,0,0,3,0,6,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step212114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212115⟩, step212116⟩, True.intro⟩, step212117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212119 : Forces 13 101 12 [1,4,0,0,3,0,6,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step304739 : Forces 13 101 13 [1,4,11,0,3,0,6,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step304740 : Forces 13 101 13 [1,4,11,12,3,0,6,0,8,10,7,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step304741 : Forces 13 101 13 [1,4,11,0,3,12,6,0,8,10,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step304742 : Forces 13 101 13 [1,4,11,0,3,0,6,12,8,10,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step212120 : Forces 13 101 12 [1,4,11,0,3,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step304739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304740⟩, True.intro⟩, step304741⟩, True.intro⟩, step304742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304743 : Forces 13 101 13 [1,4,0,11,3,0,6,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304744 : Forces 13 101 13 [1,4,12,11,3,0,6,0,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step304745 : Forces 13 101 13 [1,4,0,11,3,12,6,0,8,10,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step304746 : Forces 13 101 13 [1,4,0,11,3,0,6,12,8,10,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step212121 : Forces 13 101 12 [1,4,0,11,3,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step304743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304744⟩, True.intro⟩, True.intro⟩, step304745⟩, True.intro⟩, step304746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212122 : Forces 13 101 12 [1,4,0,0,3,11,6,0,8,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step212123 : Forces 13 101 12 [1,4,0,0,3,0,6,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step135480 : Forces 13 101 11 [1,4,0,0,3,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step212119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212120⟩, step212121⟩, True.intro⟩, step212122⟩, True.intro⟩, step212123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75529 : Forces 13 101 10 [1,4,0,0,3,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step135475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135476⟩, step135477⟩, True.intro⟩, step135478⟩, True.intro⟩, step135479⟩, True.intro⟩, step135480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35529 : Forces 13 101 9 [1,4,0,0,3,0,6,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75529
  decide +kernel

theorem step135481 : Forces 13 101 11 [1,4,0,0,3,0,6,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135482 : Forces 13 101 11 [1,4,10,0,3,0,6,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step212124 : Forces 13 101 12 [1,4,0,10,3,0,6,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step212125 : Forces 13 101 12 [1,4,11,10,3,0,6,0,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step212126 : Forces 13 101 12 [1,4,0,10,3,11,6,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step212127 : Forces 13 101 12 [1,4,0,10,3,0,6,11,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step304747 : Forces 13 101 13 [1,4,0,10,3,0,6,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304748 : Forces 13 101 13 [1,4,12,10,3,0,6,0,11,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step304749 : Forces 13 101 13 [1,4,0,10,3,12,6,0,11,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step418658 : Forces 13 101 15 [1,4,0,10,3,0,6,12,11,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418659 : Forces 13 101 15 [1,4,14,10,3,0,6,12,11,8,7,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step418660 : Forces 13 101 15 [1,4,0,10,3,14,6,12,11,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step377818 : Forces 13 101 14 [1,4,0,10,3,0,6,12,11,8,7,2] [] Required := by
  refine splitGap ?_ step418658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418659⟩, True.intro⟩, True.intro⟩, step418660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304750 : Forces 13 101 13 [1,4,0,10,3,0,6,12,11,8,7,2] [] Required := by
  refine advance 3 5 ?_ step377818
  decide +kernel

theorem step212128 : Forces 13 101 12 [1,4,0,10,3,0,6,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step304747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304748⟩, True.intro⟩, True.intro⟩, step304749⟩, True.intro⟩, step304750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135483 : Forces 13 101 11 [1,4,0,10,3,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step212124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212125⟩, True.intro⟩, True.intro⟩, step212126⟩, True.intro⟩, step212127⟩, step212128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135484 : Forces 13 101 11 [1,4,0,0,3,10,6,0,0,8,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step212129 : Forces 13 101 12 [1,4,0,0,3,0,6,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step212130 : Forces 13 101 12 [1,4,11,0,3,0,6,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step304751 : Forces 13 101 13 [1,4,0,11,3,0,6,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step304752 : Forces 13 101 13 [1,4,12,11,3,0,6,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step304753 : Forces 13 101 13 [1,4,0,11,3,12,6,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step377819 : Forces 13 101 14 [1,4,0,11,3,0,6,10,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step377820 : Forces 13 101 14 [1,4,13,11,3,0,6,10,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step377821 : Forces 13 101 14 [1,4,0,11,3,13,6,10,12,8,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step304754 : Forces 13 101 13 [1,4,0,11,3,0,6,10,12,8,7,2] [] Required := by
  refine splitGap ?_ step377819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377820⟩, True.intro⟩, True.intro⟩, step377821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212131 : Forces 13 101 12 [1,4,0,11,3,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step304751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304752⟩, True.intro⟩, True.intro⟩, step304753⟩, True.intro⟩, True.intro⟩, step304754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212132 : Forces 13 101 12 [1,4,0,0,3,11,6,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step304755 : Forces 13 101 13 [1,4,0,0,3,0,6,10,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step304756 : Forces 13 101 13 [1,4,12,0,3,0,6,10,11,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step304757 : Forces 13 101 13 [1,4,0,12,3,0,6,10,11,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step304758 : Forces 13 101 13 [1,4,0,0,3,12,6,10,11,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step212133 : Forces 13 101 12 [1,4,0,0,3,0,6,10,11,8,7,2] [] Required := by
  refine splitGap ?_ step304755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304756⟩, step304757⟩, True.intro⟩, step304758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135485 : Forces 13 101 11 [1,4,0,0,3,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step212129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212130⟩, step212131⟩, True.intro⟩, step212132⟩, True.intro⟩, True.intro⟩, step212133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212134 : Forces 13 101 12 [1,4,0,0,3,0,6,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212135 : Forces 13 101 12 [1,4,11,0,3,0,6,0,10,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step304759 : Forces 13 101 13 [1,4,0,11,3,0,6,0,10,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304760 : Forces 13 101 13 [1,4,12,11,3,0,6,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step304761 : Forces 13 101 13 [1,4,0,11,3,12,6,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step304762 : Forces 13 101 13 [1,4,0,11,3,0,6,12,10,8,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step212136 : Forces 13 101 12 [1,4,0,11,3,0,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step304759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304760⟩, True.intro⟩, True.intro⟩, step304761⟩, True.intro⟩, step304762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212137 : Forces 13 101 12 [1,4,0,0,3,11,6,0,10,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step212138 : Forces 13 101 12 [1,4,0,0,3,0,6,11,10,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step135486 : Forces 13 101 11 [1,4,0,0,3,0,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step212134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212135⟩, step212136⟩, True.intro⟩, step212137⟩, True.intro⟩, step212138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75530 : Forces 13 101 10 [1,4,0,0,3,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step135481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135482⟩, step135483⟩, True.intro⟩, step135484⟩, True.intro⟩, step135485⟩, step135486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35530 : Forces 13 101 9 [1,4,0,0,3,0,6,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step75530
  decide +kernel

theorem step15855 : Forces 13 101 8 [1,4,0,0,3,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step35524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35525⟩, step35526⟩, True.intro⟩, step35527⟩, True.intro⟩, step35528⟩, step35529⟩, step35530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15856 : Forces 13 101 8 [1,4,0,0,3,0,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
