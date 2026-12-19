import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25756 : Forces 13 101 9 [1,4,0,0,2,0,6,0,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step56739 : Forces 13 101 10 [1,4,8,0,2,0,6,0,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step56740 : Forces 13 101 10 [1,4,8,9,2,0,6,0,0,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step56741 : Forces 13 101 10 [1,4,8,0,2,9,6,0,0,0,7,3] [] Required := by
  refine priced 10000 [(357,p 0x19659290712830941488e41862083102),(1072,p 0x6554c841c3108),(714,p 0x6534c841c2908),(1071,p 0x4a52)] ?_
  decide +kernel

theorem step175496 : Forces 13 101 12 [1,4,8,0,2,0,6,9,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175497 : Forces 13 101 12 [1,4,8,11,2,0,6,9,0,0,7,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step175498 : Forces 13 101 12 [1,4,8,0,2,11,6,9,0,0,7,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step406205 : Forces 13 101 15 [1,4,8,0,2,0,6,9,11,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step406206 : Forces 13 101 15 [1,4,8,14,2,0,6,9,11,0,7,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step406207 : Forces 13 101 15 [1,4,8,0,2,14,6,9,11,0,7,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step444830 : Forces 13 101 17 [1,4,8,0,2,0,6,9,11,14,7,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444831 : Forces 13 101 17 [1,4,8,16,2,0,6,9,11,14,7,3] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step444832 : Forces 13 101 17 [1,4,8,0,2,16,6,9,11,14,7,3] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step433077 : Forces 13 101 16 [1,4,8,0,2,0,6,9,11,14,7,3] [] Required := by
  refine splitGap ?_ step444830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444831⟩, True.intro⟩, step444832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406208 : Forces 13 101 15 [1,4,8,0,2,0,6,9,11,14,7,3] [] Required := by
  refine advance 6 8 ?_ step433077
  decide +kernel

theorem step353768 : Forces 13 101 14 [1,4,8,0,2,0,6,9,11,0,7,3] [] Required := by
  refine splitGap ?_ step406205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406206⟩, True.intro⟩, step406207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263564 : Forces 13 101 13 [1,4,8,0,2,0,6,9,11,0,7,3] [] Required := by
  refine advance 0 3 ?_ step353768
  decide +kernel

theorem step175499 : Forces 13 101 12 [1,4,8,0,2,0,6,9,11,0,7,3] [] Required := by
  refine advance 1 3 ?_ step263564
  decide +kernel

theorem step406209 : Forces 13 101 15 [1,4,8,0,2,0,6,9,0,11,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step406210 : Forces 13 101 15 [1,4,8,14,2,0,6,9,0,11,7,3] [] Required := by
  refine priced 10003 [(571,p 0x64c4a0524e4483143188),(858,p 0x54a4a04a4e4483143188)] ?_
  decide +kernel

theorem step406211 : Forces 13 101 15 [1,4,8,0,2,14,6,9,0,11,7,3] [] Required := by
  refine priced 2 [(1,p 0x94a42908),(1,p 0x4a52)] ?_
  decide +kernel

theorem step444833 : Forces 13 101 17 [1,4,8,0,2,0,6,9,14,11,7,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444834 : Forces 13 101 17 [1,4,8,16,2,0,6,9,14,11,7,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step444835 : Forces 13 101 17 [1,4,8,0,2,16,6,9,14,11,7,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step433078 : Forces 13 101 16 [1,4,8,0,2,0,6,9,14,11,7,3] [] Required := by
  refine splitGap ?_ step444833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444834⟩, True.intro⟩, step444835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406212 : Forces 13 101 15 [1,4,8,0,2,0,6,9,14,11,7,3] [] Required := by
  refine advance 6 8 ?_ step433078
  decide +kernel

theorem step353769 : Forces 13 101 14 [1,4,8,0,2,0,6,9,0,11,7,3] [] Required := by
  refine splitGap ?_ step406209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406210⟩, True.intro⟩, step406211⟩, True.intro⟩, True.intro⟩, step406212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263565 : Forces 13 101 13 [1,4,8,0,2,0,6,9,0,11,7,3] [] Required := by
  refine advance 0 3 ?_ step353769
  decide +kernel

theorem step175500 : Forces 13 101 12 [1,4,8,0,2,0,6,9,0,11,7,3] [] Required := by
  refine advance 1 3 ?_ step263565
  decide +kernel

theorem step108883 : Forces 13 101 11 [1,4,8,0,2,0,6,9,0,0,7,3] [] Required := by
  refine splitGap ?_ step175496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175497⟩, True.intro⟩, step175498⟩, True.intro⟩, True.intro⟩, step175499⟩, step175500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56742 : Forces 13 101 10 [1,4,8,0,2,0,6,9,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108883
  decide +kernel

theorem step175501 : Forces 13 101 12 [1,4,8,0,2,0,6,0,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175502 : Forces 13 101 12 [1,4,8,11,2,0,6,0,9,0,7,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step175503 : Forces 13 101 12 [1,4,8,0,2,11,6,0,9,0,7,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step406213 : Forces 13 101 15 [1,4,8,0,2,0,6,11,9,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step406214 : Forces 13 101 15 [1,4,8,14,2,0,6,11,9,0,7,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step406215 : Forces 13 101 15 [1,4,8,0,2,14,6,11,9,0,7,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step433079 : Forces 13 101 16 [1,4,8,0,2,0,6,11,9,14,7,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step433080 : Forces 13 101 16 [1,4,8,15,2,0,6,11,9,14,7,3] [] Required := by
  refine collision 0 5 8 11 30 ?_
  decide +kernel

theorem step433081 : Forces 13 101 16 [1,4,8,0,2,15,6,11,9,14,7,3] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step406216 : Forces 13 101 15 [1,4,8,0,2,0,6,11,9,14,7,3] [] Required := by
  refine splitGap ?_ step433079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433080⟩, True.intro⟩, step433081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353770 : Forces 13 101 14 [1,4,8,0,2,0,6,11,9,0,7,3] [] Required := by
  refine splitGap ?_ step406213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406214⟩, True.intro⟩, step406215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263566 : Forces 13 101 13 [1,4,8,0,2,0,6,11,9,0,7,3] [] Required := by
  refine advance 0 3 ?_ step353770
  decide +kernel

theorem step175504 : Forces 13 101 12 [1,4,8,0,2,0,6,11,9,0,7,3] [] Required := by
  refine advance 1 3 ?_ step263566
  decide +kernel

theorem step406217 : Forces 13 101 15 [1,4,8,0,2,0,6,0,9,11,7,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step406218 : Forces 13 101 15 [1,4,8,14,2,0,6,0,9,11,7,3] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step406219 : Forces 13 101 15 [1,4,8,0,2,14,6,0,9,11,7,3] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step406220 : Forces 13 101 15 [1,4,8,0,2,0,6,14,9,11,7,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step353771 : Forces 13 101 14 [1,4,8,0,2,0,6,0,9,11,7,3] [] Required := by
  refine splitGap ?_ step406217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406218⟩, True.intro⟩, step406219⟩, True.intro⟩, step406220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263567 : Forces 13 101 13 [1,4,8,0,2,0,6,0,9,11,7,3] [] Required := by
  refine advance 0 3 ?_ step353771
  decide +kernel

theorem step175505 : Forces 13 101 12 [1,4,8,0,2,0,6,0,9,11,7,3] [] Required := by
  refine advance 1 3 ?_ step263567
  decide +kernel

theorem step108884 : Forces 13 101 11 [1,4,8,0,2,0,6,0,9,0,7,3] [] Required := by
  refine splitGap ?_ step175501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175502⟩, True.intro⟩, step175503⟩, True.intro⟩, step175504⟩, True.intro⟩, step175505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56743 : Forces 13 101 10 [1,4,8,0,2,0,6,0,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108884
  decide +kernel

theorem step175506 : Forces 13 101 12 [1,4,8,0,2,0,6,0,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step175507 : Forces 13 101 12 [1,4,8,11,2,0,6,0,0,9,7,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step175508 : Forces 13 101 12 [1,4,8,0,2,11,6,0,0,9,7,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step406221 : Forces 13 101 15 [1,4,8,0,2,0,6,11,0,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step406222 : Forces 13 101 15 [1,4,8,14,2,0,6,11,0,9,7,3] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step406223 : Forces 13 101 15 [1,4,8,0,2,14,6,11,0,9,7,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step433082 : Forces 13 101 16 [1,4,8,0,2,0,6,11,14,9,7,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step433083 : Forces 13 101 16 [1,4,8,15,2,0,6,11,14,9,7,3] [] Required := by
  refine collision 0 5 8 11 30 ?_
  decide +kernel

theorem step433084 : Forces 13 101 16 [1,4,8,0,2,15,6,11,14,9,7,3] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step406224 : Forces 13 101 15 [1,4,8,0,2,0,6,11,14,9,7,3] [] Required := by
  refine splitGap ?_ step433082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433083⟩, True.intro⟩, step433084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353772 : Forces 13 101 14 [1,4,8,0,2,0,6,11,0,9,7,3] [] Required := by
  refine splitGap ?_ step406221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406222⟩, True.intro⟩, step406223⟩, True.intro⟩, True.intro⟩, step406224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263568 : Forces 13 101 13 [1,4,8,0,2,0,6,11,0,9,7,3] [] Required := by
  refine advance 0 3 ?_ step353772
  decide +kernel

theorem step175509 : Forces 13 101 12 [1,4,8,0,2,0,6,11,0,9,7,3] [] Required := by
  refine advance 1 3 ?_ step263568
  decide +kernel

theorem step406225 : Forces 13 101 15 [1,4,8,0,2,0,6,0,11,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step406226 : Forces 13 101 15 [1,4,8,14,2,0,6,0,11,9,7,3] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step406227 : Forces 13 101 15 [1,4,8,0,2,14,6,0,11,9,7,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step406228 : Forces 13 101 15 [1,4,8,0,2,0,6,14,11,9,7,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step353773 : Forces 13 101 14 [1,4,8,0,2,0,6,0,11,9,7,3] [] Required := by
  refine splitGap ?_ step406225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406226⟩, True.intro⟩, step406227⟩, True.intro⟩, step406228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263569 : Forces 13 101 13 [1,4,8,0,2,0,6,0,11,9,7,3] [] Required := by
  refine advance 0 3 ?_ step353773
  decide +kernel

theorem step175510 : Forces 13 101 12 [1,4,8,0,2,0,6,0,11,9,7,3] [] Required := by
  refine advance 1 3 ?_ step263569
  decide +kernel

theorem step108885 : Forces 13 101 11 [1,4,8,0,2,0,6,0,0,9,7,3] [] Required := by
  refine splitGap ?_ step175506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175507⟩, True.intro⟩, step175508⟩, True.intro⟩, step175509⟩, step175510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56744 : Forces 13 101 10 [1,4,8,0,2,0,6,0,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step108885
  decide +kernel

theorem step25757 : Forces 13 101 9 [1,4,8,0,2,0,6,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step56739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56740⟩, True.intro⟩, step56741⟩, True.intro⟩, step56742⟩, step56743⟩, step56744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25758 : Forces 13 101 9 [1,4,0,8,2,0,6,0,0,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step25759 : Forces 13 101 9 [1,4,0,0,2,8,6,0,0,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step56745 : Forces 13 101 10 [1,4,0,0,2,0,6,8,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step56746 : Forces 13 101 10 [1,4,9,0,2,0,6,8,0,0,7,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step56747 : Forces 13 101 10 [1,4,0,9,2,0,6,8,0,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x1964b4a0524e448314418834518828c2),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step56748 : Forces 13 101 10 [1,4,0,0,2,9,6,8,0,0,7,3] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0524e25261292913c618830c2),(1072,p 0x32a92940d1c318818c2),(714,p 0x32992940b1c318818c2),(1071,p 0x4a52)] ?_
  decide +kernel

theorem step56749 : Forces 13 101 10 [1,4,0,0,2,0,6,8,9,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step175511 : Forces 13 101 12 [1,4,0,0,2,0,6,8,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175512 : Forces 13 101 12 [1,4,11,0,2,0,6,8,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step263570 : Forces 13 101 13 [1,4,0,11,2,0,6,8,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step263571 : Forces 13 101 13 [1,4,12,11,2,0,6,8,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263572 : Forces 13 101 13 [1,4,0,11,2,12,6,8,0,9,7,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step263573 : Forces 13 101 13 [1,4,0,11,2,0,6,8,12,9,7,3] [] Required := by
  refine priced 9997 [(241,p 0x4c8314418834518828c2),(602,p 0x44831441882c518828c2),(241,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step175513 : Forces 13 101 12 [1,4,0,11,2,0,6,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step263570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263571⟩, True.intro⟩, True.intro⟩, step263572⟩, True.intro⟩, True.intro⟩, step263573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175514 : Forces 13 101 12 [1,4,0,0,2,11,6,8,0,9,7,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step175515 : Forces 13 101 12 [1,4,0,0,2,0,6,8,11,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step108886 : Forces 13 101 11 [1,4,0,0,2,0,6,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step175511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175512⟩, step175513⟩, True.intro⟩, step175514⟩, True.intro⟩, True.intro⟩, step175515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56750 : Forces 13 101 10 [1,4,0,0,2,0,6,8,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step108886
  decide +kernel

theorem step25760 : Forces 13 101 9 [1,4,0,0,2,0,6,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step56745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56746⟩, step56747⟩, True.intro⟩, step56748⟩, True.intro⟩, True.intro⟩, step56749⟩, step56750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56751 : Forces 13 101 10 [1,4,0,0,2,0,6,0,8,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175516 : Forces 13 101 12 [1,4,9,0,2,0,6,0,8,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175517 : Forces 13 101 12 [1,4,9,11,2,0,6,0,8,0,7,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step175518 : Forces 13 101 12 [1,4,9,0,2,11,6,0,8,0,7,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step263574 : Forces 13 101 13 [1,4,9,0,2,0,6,11,8,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263575 : Forces 13 101 13 [1,4,9,12,2,0,6,11,8,0,7,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step263576 : Forces 13 101 13 [1,4,9,0,2,12,6,11,8,0,7,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step263577 : Forces 13 101 13 [1,4,9,0,2,0,6,11,8,12,7,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step175519 : Forces 13 101 12 [1,4,9,0,2,0,6,11,8,0,7,3] [] Required := by
  refine splitGap ?_ step263574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263575⟩, True.intro⟩, step263576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263578 : Forces 13 101 13 [1,4,9,0,2,0,6,0,8,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step263579 : Forces 13 101 13 [1,4,9,12,2,0,6,0,8,11,7,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step263580 : Forces 13 101 13 [1,4,9,0,2,12,6,0,8,11,7,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step263581 : Forces 13 101 13 [1,4,9,0,2,0,6,12,8,11,7,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step175520 : Forces 13 101 12 [1,4,9,0,2,0,6,0,8,11,7,3] [] Required := by
  refine splitGap ?_ step263578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263579⟩, True.intro⟩, step263580⟩, True.intro⟩, step263581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108887 : Forces 13 101 11 [1,4,9,0,2,0,6,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step175516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175517⟩, True.intro⟩, step175518⟩, True.intro⟩, step175519⟩, True.intro⟩, step175520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56752 : Forces 13 101 10 [1,4,9,0,2,0,6,0,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108887
  decide +kernel

theorem step56753 : Forces 13 101 10 [1,4,0,9,2,0,6,0,8,0,7,3] [] Required := by
  refine priced 9998 [(357,p 0x19314932520e4c9314418834518828c2),(179,p 0x1931492e520e44831439882c518828c2),(535,p 0x1931492a4a0e44831439882c518828c2),(1072,p 0x5294)] ?_
  decide +kernel

theorem step263582 : Forces 13 101 13 [1,4,0,0,2,9,6,0,8,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step263583 : Forces 13 101 13 [1,4,12,0,2,9,6,0,8,0,7,3] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step263584 : Forces 13 101 13 [1,4,0,12,2,9,6,0,8,0,7,3] [] Required := by
  refine priced 9995 [(333,p 0xc98a499310714830a4144a083c718838c2),(500,p 0x64c524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step263585 : Forces 13 101 13 [1,4,0,0,2,9,6,12,8,0,7,3] [] Required := by
  refine priced 10006 [(417,p 0xc98a48c520628e294614a2933c718838c2),(972,p 0xc94a48b1c318818c2),(278,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step353774 : Forces 13 101 14 [1,4,0,0,2,9,6,0,8,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step353775 : Forces 13 101 14 [1,4,13,0,2,9,6,0,8,12,7,3] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step353776 : Forces 13 101 14 [1,4,0,13,2,9,6,0,8,12,7,3] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step353777 : Forces 13 101 14 [1,4,0,0,2,9,6,13,8,12,7,3] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step263586 : Forces 13 101 13 [1,4,0,0,2,9,6,0,8,12,7,3] [] Required := by
  refine splitGap ?_ step353774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353775⟩, step353776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175521 : Forces 13 101 12 [1,4,0,0,2,9,6,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step263582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263583⟩, step263584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263585⟩, True.intro⟩, step263586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108888 : Forces 13 101 11 [1,4,0,0,2,9,6,0,8,0,7,3] [] Required := by
  refine advance 4 6 ?_ step175521
  decide +kernel

theorem step56754 : Forces 13 101 10 [1,4,0,0,2,9,6,0,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step108888
  decide +kernel

theorem step56755 : Forces 13 101 10 [1,4,0,0,2,0,6,9,8,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step175522 : Forces 13 101 12 [1,4,0,0,2,0,6,0,8,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175523 : Forces 13 101 12 [1,4,11,0,2,0,6,0,8,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step263587 : Forces 13 101 13 [1,4,0,11,2,0,6,0,8,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step263588 : Forces 13 101 13 [1,4,12,11,2,0,6,0,8,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263589 : Forces 13 101 13 [1,4,0,11,2,12,6,0,8,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step263590 : Forces 13 101 13 [1,4,0,11,2,0,6,12,8,9,7,3] [] Required := by
  refine priced 9997 [(241,p 0x4c8314418834518828c2),(602,p 0x44831441882c518828c2),(241,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step175524 : Forces 13 101 12 [1,4,0,11,2,0,6,0,8,9,7,3] [] Required := by
  refine splitGap ?_ step263587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263588⟩, True.intro⟩, True.intro⟩, step263589⟩, True.intro⟩, step263590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175525 : Forces 13 101 12 [1,4,0,0,2,11,6,0,8,9,7,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step175526 : Forces 13 101 12 [1,4,0,0,2,0,6,11,8,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step108889 : Forces 13 101 11 [1,4,0,0,2,0,6,0,8,9,7,3] [] Required := by
  refine splitGap ?_ step175522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175523⟩, step175524⟩, True.intro⟩, step175525⟩, True.intro⟩, step175526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56756 : Forces 13 101 10 [1,4,0,0,2,0,6,0,8,9,7,3] [] Required := by
  refine advance 10 12 ?_ step108889
  decide +kernel

theorem step25761 : Forces 13 101 9 [1,4,0,0,2,0,6,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step56751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56752⟩, step56753⟩, True.intro⟩, step56754⟩, True.intro⟩, step56755⟩, True.intro⟩, step56756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56757 : Forces 13 101 10 [1,4,0,0,2,0,6,0,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175527 : Forces 13 101 12 [1,4,9,0,2,0,6,0,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step175528 : Forces 13 101 12 [1,4,9,11,2,0,6,0,0,8,7,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step175529 : Forces 13 101 12 [1,4,9,0,2,11,6,0,0,8,7,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step263591 : Forces 13 101 13 [1,4,9,0,2,0,6,11,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step263592 : Forces 13 101 13 [1,4,9,12,2,0,6,11,0,8,7,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step263593 : Forces 13 101 13 [1,4,9,0,2,12,6,11,0,8,7,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step444836 : Forces 13 101 17 [1,4,9,0,2,0,6,11,12,8,7,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444837 : Forces 13 101 17 [1,4,9,16,2,0,6,11,12,8,7,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step444838 : Forces 13 101 17 [1,4,9,0,2,16,6,11,12,8,7,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step433085 : Forces 13 101 16 [1,4,9,0,2,0,6,11,12,8,7,3] [] Required := by
  refine splitGap ?_ step444836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444837⟩, True.intro⟩, step444838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406229 : Forces 13 101 15 [1,4,9,0,2,0,6,11,12,8,7,3] [] Required := by
  refine advance 9 11 ?_ step433085
  decide +kernel

theorem step353778 : Forces 13 101 14 [1,4,9,0,2,0,6,11,12,8,7,3] [] Required := by
  refine advance 0 3 ?_ step406229
  decide +kernel

theorem step263594 : Forces 13 101 13 [1,4,9,0,2,0,6,11,12,8,7,3] [] Required := by
  refine advance 1 3 ?_ step353778
  decide +kernel

theorem step175530 : Forces 13 101 12 [1,4,9,0,2,0,6,11,0,8,7,3] [] Required := by
  refine splitGap ?_ step263591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263592⟩, True.intro⟩, step263593⟩, True.intro⟩, True.intro⟩, step263594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263595 : Forces 13 101 13 [1,4,9,0,2,0,6,0,11,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step263596 : Forces 13 101 13 [1,4,9,12,2,0,6,0,11,8,7,3] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step263597 : Forces 13 101 13 [1,4,9,0,2,12,6,0,11,8,7,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step263598 : Forces 13 101 13 [1,4,9,0,2,0,6,12,11,8,7,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step175531 : Forces 13 101 12 [1,4,9,0,2,0,6,0,11,8,7,3] [] Required := by
  refine splitGap ?_ step263595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263596⟩, True.intro⟩, step263597⟩, True.intro⟩, step263598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108890 : Forces 13 101 11 [1,4,9,0,2,0,6,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step175527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175528⟩, True.intro⟩, step175529⟩, True.intro⟩, step175530⟩, step175531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56758 : Forces 13 101 10 [1,4,9,0,2,0,6,0,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step108890
  decide +kernel

theorem step56759 : Forces 13 101 10 [1,4,0,9,2,0,6,0,0,8,7,3] [] Required := by
  refine priced 10000 [(833,p 0xcae520e44831439882c518828c2),(278,p 0xcaa4a0e44831439882c518828c2),(556,p 0x1321081a318a)] ?_
  decide +kernel

theorem step56760 : Forces 13 101 10 [1,4,0,0,2,9,6,0,0,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step56761 : Forces 13 101 10 [1,4,0,0,2,0,6,9,0,8,7,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step175532 : Forces 13 101 12 [1,4,0,0,2,0,6,0,9,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175533 : Forces 13 101 12 [1,4,11,0,2,0,6,0,9,8,7,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step263599 : Forces 13 101 13 [1,4,0,11,2,0,6,0,9,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step263600 : Forces 13 101 13 [1,4,12,11,2,0,6,0,9,8,7,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step263601 : Forces 13 101 13 [1,4,0,11,2,12,6,0,9,8,7,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step263602 : Forces 13 101 13 [1,4,0,11,2,0,6,12,9,8,7,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step175534 : Forces 13 101 12 [1,4,0,11,2,0,6,0,9,8,7,3] [] Required := by
  refine splitGap ?_ step263599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263600⟩, True.intro⟩, True.intro⟩, step263601⟩, True.intro⟩, step263602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175535 : Forces 13 101 12 [1,4,0,0,2,11,6,0,9,8,7,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step175536 : Forces 13 101 12 [1,4,0,0,2,0,6,11,9,8,7,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step108891 : Forces 13 101 11 [1,4,0,0,2,0,6,0,9,8,7,3] [] Required := by
  refine splitGap ?_ step175532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175533⟩, step175534⟩, True.intro⟩, step175535⟩, True.intro⟩, step175536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56762 : Forces 13 101 10 [1,4,0,0,2,0,6,0,9,8,7,3] [] Required := by
  refine advance 10 12 ?_ step108891
  decide +kernel

theorem step25762 : Forces 13 101 9 [1,4,0,0,2,0,6,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step56757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56758⟩, step56759⟩, True.intro⟩, step56760⟩, True.intro⟩, step56761⟩, step56762⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11680 : Forces 13 101 8 [1,4,0,0,2,0,6,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step25756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25757⟩, step25758⟩, True.intro⟩, step25759⟩, True.intro⟩, step25760⟩, step25761⟩, step25762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11681 : Forces 13 101 8 [1,4,0,0,2,0,0,6,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step25763 : Forces 13 101 9 [1,4,7,0,2,0,0,6,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c831478a41852082902),(1,p 0xcb2c92941344731468841842082102),(1,p 0xcb299294113c63142908)] ?_
  decide +kernel

theorem step25764 : Forces 13 101 9 [1,4,7,8,2,0,0,6,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134c83143988),(1,p 0xcb2c9294134473143188),(1,p 0x6594c94a089e318a)] ?_
  decide +kernel

theorem step25765 : Forces 13 101 9 [1,4,7,0,2,8,0,6,0,0,0,3] [] Required := by
  refine priced 10005 [(667,p 0x65964c4a0a92730939488e41862083102),(133,p 0x1955325282239cc),(800,p 0x6554c94a039ce),(133,p 0x195494a439ce),(1267,p 0x325294)] ?_
  decide +kernel

theorem step25766 : Forces 13 101 9 [1,4,7,0,2,0,8,6,0,0,0,3] [] Required := by
  refine priced 10001 [(556,p 0x65964b4a0524e44831468a41852082902),(555,p 0x6595ca4a04a4e44831468a41852082902),(556,p 0x65525291a318a),(1111,p 0x195494a4318c)] ?_
  decide +kernel

theorem step25767 : Forces 13 101 9 [1,4,7,0,2,0,0,6,8,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x659314918a4154c931468c41852082902)] ?_
  decide +kernel

theorem step56763 : Forces 13 101 10 [1,4,7,0,2,0,0,6,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step56764 : Forces 13 101 10 [1,4,7,9,2,0,0,6,0,8,0,3] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step56765 : Forces 13 101 10 [1,4,7,0,2,9,0,6,0,8,0,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step56766 : Forces 13 101 10 [1,4,7,0,2,0,9,6,0,8,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x62d625291a318a)] ?_
  decide +kernel

theorem step56767 : Forces 13 101 10 [1,4,7,0,2,0,0,6,9,8,0,3] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(556,p 0xc5ac89a318a)] ?_
  decide +kernel

theorem step56768 : Forces 13 101 10 [1,4,7,0,2,0,0,6,0,8,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step25768 : Forces 13 101 9 [1,4,7,0,2,0,0,6,0,8,0,3] [] Required := by
  refine splitGap ?_ step56763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56764⟩, True.intro⟩, step56765⟩, step56766⟩, True.intro⟩, step56767⟩, True.intro⟩, step56768⟩, True.intro⟩
  decide +kernel

theorem step25769 : Forces 13 101 9 [1,4,7,0,2,0,0,6,0,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step11682 : Forces 13 101 8 [1,4,7,0,2,0,0,6,0,0,0,3] [] Required := by
  refine splitGap ?_ step25763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25764⟩, True.intro⟩, step25765⟩, step25766⟩, True.intro⟩, step25767⟩, step25768⟩, step25769⟩, True.intro⟩
  decide +kernel

theorem step11683 : Forces 13 101 8 [1,4,0,7,2,0,0,6,0,0,0,3] [] Required := by
  refine priced 10002 [(175,p 0xcb2c9894174c8314418834618830c2),(176,p 0xcb2c9894154c8314418834618830c2),(409,p 0xcb2c98941544831441882c518828c2),(176,p 0xcb2c96941544831441882c518828c2),(58,p 0xcb2b94941134631431882c518828c2)] ?_
  decide +kernel

theorem step25770 : Forces 13 101 9 [1,4,0,0,2,7,0,6,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step25771 : Forces 13 101 9 [1,4,8,0,2,7,0,6,0,0,0,3] [] Required := by
  refine priced 10005 [(667,p 0x65964c4a0a92730939488e41862083102),(133,p 0x1955325282239cc),(800,p 0x6554c94a039ce),(133,p 0x195494a439ce),(1267,p 0x325294)] ?_
  decide +kernel

theorem step25772 : Forces 13 101 9 [1,4,0,8,2,7,0,6,0,0,0,3] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step25773 : Forces 13 101 9 [1,4,0,0,2,7,8,6,0,0,0,3] [] Required := by
  refine priced 10000 [(833,p 0x32cb26250252712930f2c518828c2),(834,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step25774 : Forces 13 101 9 [1,4,0,0,2,7,0,6,8,0,0,3] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step25775 : Forces 13 101 9 [1,4,0,0,2,7,0,6,0,8,0,3] [] Required := by
  refine priced 9999 [(143,p 0x64c5a8c98941528e612729134618830c2),(428,p 0x64c5a8c98941528e612728f34618830c2),(143,p 0x64c5a8c98941524e612728f34618830c2),(286,p 0x64c5a8a92941120e60e728b1c318818c2),(571,p 0xb5ac18c6),(2572,p 0x5ad6)] ?_
  decide +kernel

theorem step108892 : Forces 13 101 11 [1,4,0,0,2,7,0,6,0,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step108893 : Forces 13 101 11 [1,4,10,0,2,7,0,6,0,0,8,3] [] Required := by
  refine priced 9997 [(714,p 0x1964c4a0a92730939488c41862083102),(1429,p 0x5494a439ce)] ?_
  decide +kernel

theorem step108894 : Forces 13 101 11 [1,4,0,10,2,7,0,6,0,0,8,3] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0990730839441c834518828c2),(1,p 0x5494a439ce)] ?_
  decide +kernel

theorem step108895 : Forces 13 101 11 [1,4,0,0,2,7,10,6,0,0,8,3] [] Required := by
  refine priced 9999 [(182,p 0x1964c4a0624e2d2614929344818840c2),(60,p 0x1964c4a0624e2d2614929334618830c2),(182,p 0x1964c4a0624e292614929334618830c2),(1273,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step108896 : Forces 13 101 11 [1,4,0,0,2,7,0,6,10,0,8,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a41524e612728f34518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step263603 : Forces 13 101 13 [1,4,0,0,2,7,0,6,0,10,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step353779 : Forces 13 101 14 [1,4,12,0,2,7,0,6,0,10,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step353780 : Forces 13 101 14 [1,4,12,13,2,7,0,6,0,10,8,3] [] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step406230 : Forces 13 101 15 [1,4,12,0,2,7,13,6,0,10,8,3] [14] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step406231 : Forces 13 101 15 [1,4,12,14,2,7,13,6,0,10,8,3] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step406232 : Forces 13 101 15 [1,4,12,0,2,7,13,6,14,10,8,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step353781 : Forces 13 101 14 [1,4,12,0,2,7,13,6,0,10,8,3] [] Required := by
  refine splitGap ?_ step406230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406233 : Forces 13 101 15 [1,4,12,0,2,7,0,6,13,10,8,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step406234 : Forces 13 101 15 [1,4,12,14,2,7,0,6,13,10,8,3] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step406235 : Forces 13 101 15 [1,4,12,0,2,7,14,6,13,10,8,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step353782 : Forces 13 101 14 [1,4,12,0,2,7,0,6,13,10,8,3] [] Required := by
  refine splitGap ?_ step406233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406234⟩, True.intro⟩, True.intro⟩, step406235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263604 : Forces 13 101 13 [1,4,12,0,2,7,0,6,0,10,8,3] [] Required := by
  refine splitGap ?_ step353779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353780⟩, True.intro⟩, True.intro⟩, step353781⟩, True.intro⟩, step353782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263605 : Forces 13 101 13 [1,4,0,12,2,7,0,6,0,10,8,3] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step263606 : Forces 13 101 13 [1,4,0,0,2,7,12,6,0,10,8,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step263607 : Forces 13 101 13 [1,4,0,0,2,7,0,6,12,10,8,3] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step175537 : Forces 13 101 12 [1,4,0,0,2,7,0,6,0,10,8,3] [] Required := by
  refine splitGap ?_ step263603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263604⟩, step263605⟩, True.intro⟩, True.intro⟩, step263606⟩, True.intro⟩, step263607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108897 : Forces 13 101 11 [1,4,0,0,2,7,0,6,0,10,8,3] [] Required := by
  refine advance 10 12 ?_ step175537
  decide +kernel

theorem step56769 : Forces 13 101 10 [1,4,0,0,2,7,0,6,0,0,8,3] [] Required := by
  refine splitGap ?_ step108892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108893⟩, step108894⟩, True.intro⟩, True.intro⟩, step108895⟩, True.intro⟩, step108896⟩, step108897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25776 : Forces 13 101 9 [1,4,0,0,2,7,0,6,0,0,8,3] [] Required := by
  refine advance 4 6 ?_ step56769
  decide +kernel

theorem step11684 : Forces 13 101 8 [1,4,0,0,2,7,0,6,0,0,0,3] [] Required := by
  refine splitGap ?_ step25770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25771⟩, step25772⟩, True.intro⟩, True.intro⟩, step25773⟩, True.intro⟩, step25774⟩, step25775⟩, step25776⟩, True.intro⟩
  decide +kernel

theorem step25777 : Forces 13 101 9 [1,4,0,0,2,0,7,6,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step25778 : Forces 13 101 9 [1,4,8,0,2,0,7,6,0,0,0,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step25779 : Forces 13 101 9 [1,4,0,8,2,0,7,6,0,0,0,3] [] Required := by
  refine priced 28 [(1,p 0x65964c4a0524e4c8314418834518828c2),(1,p 0x65964c4a04a4e4c831439882c518828c2),(1,p 0x65964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step25780 : Forces 13 101 9 [1,4,0,0,2,8,7,6,0,0,0,3] [] Required := by
  refine priced 10000 [(833,p 0x32cb26250252712930f2c518828c2),(834,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step25781 : Forces 13 101 9 [1,4,0,0,2,0,7,6,8,0,0,3] [] Required := by
  refine priced 9998 [(85,p 0x659314918a40c51ca94628f34518828c2),(84,p 0x659314918a40b51c992628f34518828c2),(678,p 0x659314918a40a51c992628f34518828c2),(85,p 0x659314918a40a51c890628b2c518828c2),(254,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step56770 : Forces 13 101 10 [1,4,0,0,2,0,7,6,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step56771 : Forces 13 101 10 [1,4,9,0,2,0,7,6,0,8,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step56772 : Forces 13 101 10 [1,4,0,9,2,0,7,6,0,8,0,3] [] Required := by
  refine priced 28 [(1,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step56773 : Forces 13 101 10 [1,4,0,0,2,9,7,6,0,8,0,3] [] Required := by
  refine priced 10004 [(417,p 0x3262d464c4a0624e2d261492913c718838c2),(83,p 0xc98b519292812938f34618830c2),(500,p 0x64c5a8a92940b1c318818c2),(417,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step56774 : Forces 13 101 10 [1,4,0,0,2,0,7,6,9,8,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step108898 : Forces 13 101 11 [1,4,0,0,2,0,7,6,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175538 : Forces 13 101 12 [1,4,10,0,2,0,7,6,0,8,9,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step175539 : Forces 13 101 12 [1,4,10,11,2,0,7,6,0,8,9,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step175540 : Forces 13 101 12 [1,4,10,0,2,11,7,6,0,8,9,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step175541 : Forces 13 101 12 [1,4,10,0,2,0,7,6,11,8,9,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step108899 : Forces 13 101 11 [1,4,10,0,2,0,7,6,0,8,9,3] [] Required := by
  refine splitGap ?_ step175538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175539⟩, True.intro⟩, step175540⟩, True.intro⟩, True.intro⟩, step175541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108900 : Forces 13 101 11 [1,4,0,10,2,0,7,6,0,8,9,3] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step108901 : Forces 13 101 11 [1,4,0,0,2,10,7,6,0,8,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step108902 : Forces 13 101 11 [1,4,0,0,2,0,7,6,10,8,9,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step56775 : Forces 13 101 10 [1,4,0,0,2,0,7,6,0,8,9,3] [] Required := by
  refine splitGap ?_ step108898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108899⟩, step108900⟩, True.intro⟩, step108901⟩, True.intro⟩, True.intro⟩, step108902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25782 : Forces 13 101 9 [1,4,0,0,2,0,7,6,0,8,0,3] [] Required := by
  refine splitGap ?_ step56770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56771⟩, step56772⟩, True.intro⟩, step56773⟩, True.intro⟩, True.intro⟩, step56774⟩, True.intro⟩, step56775⟩, True.intro⟩
  decide +kernel

theorem step56776 : Forces 13 101 10 [1,4,0,0,2,0,7,6,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step56777 : Forces 13 101 10 [1,4,9,0,2,0,7,6,0,0,8,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step56778 : Forces 13 101 10 [1,4,0,9,2,0,7,6,0,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step56779 : Forces 13 101 10 [1,4,0,0,2,9,7,6,0,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step56780 : Forces 13 101 10 [1,4,0,0,2,0,7,6,9,0,8,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step108903 : Forces 13 101 11 [1,4,0,0,2,0,7,6,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step263608 : Forces 13 101 13 [1,4,10,0,2,0,7,6,0,9,8,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step263609 : Forces 13 101 13 [1,4,10,12,2,0,7,6,0,9,8,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step263610 : Forces 13 101 13 [1,4,10,0,2,12,7,6,0,9,8,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step263611 : Forces 13 101 13 [1,4,10,0,2,0,7,6,12,9,8,3] [] Required := by
  refine priced 10 [(1,p 0x4c931478a41852082902)] ?_
  decide +kernel

theorem step175542 : Forces 13 101 12 [1,4,10,0,2,0,7,6,0,9,8,3] [] Required := by
  refine splitGap ?_ step263608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263609⟩, True.intro⟩, step263610⟩, True.intro⟩, True.intro⟩, step263611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108904 : Forces 13 101 11 [1,4,10,0,2,0,7,6,0,9,8,3] [] Required := by
  refine advance 10 12 ?_ step175542
  decide +kernel

theorem step108905 : Forces 13 101 11 [1,4,0,10,2,0,7,6,0,9,8,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step108906 : Forces 13 101 11 [1,4,0,0,2,10,7,6,0,9,8,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step108907 : Forces 13 101 11 [1,4,0,0,2,0,7,6,10,9,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step56781 : Forces 13 101 10 [1,4,0,0,2,0,7,6,0,9,8,3] [] Required := by
  refine splitGap ?_ step108903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108904⟩, step108905⟩, True.intro⟩, step108906⟩, True.intro⟩, True.intro⟩, step108907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25783 : Forces 13 101 9 [1,4,0,0,2,0,7,6,0,0,8,3] [] Required := by
  refine splitGap ?_ step56776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56777⟩, step56778⟩, True.intro⟩, step56779⟩, True.intro⟩, True.intro⟩, step56780⟩, step56781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11685 : Forces 13 101 8 [1,4,0,0,2,0,7,6,0,0,0,3] [] Required := by
  refine splitGap ?_ step25777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25778⟩, step25779⟩, True.intro⟩, step25780⟩, True.intro⟩, True.intro⟩, step25781⟩, step25782⟩, step25783⟩, True.intro⟩
  decide +kernel

theorem step11686 : Forces 13 101 8 [1,4,0,0,2,0,0,6,7,0,0,3] [] Required := by
  refine priced 10002 [(236,p 0xcb2629231482ea92628f34618830c2),(40,p 0xcb2629231482ea92628d34618828c2),(236,p 0xcb2629231482a992628d34618828c2),(433,p 0xcb2629231482a990628d2c518828c2),(79,p 0xc5ac89a318a1c318818c2)] ?_
  decide +kernel

end Pure13L101
