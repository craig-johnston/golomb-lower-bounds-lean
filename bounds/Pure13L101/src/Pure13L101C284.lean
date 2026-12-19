import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25962 : Forces 13 101 9 [1,5,0,0,2,0,4,0,0,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step57041 : Forces 13 101 10 [1,5,8,0,2,0,4,0,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step57042 : Forces 13 101 10 [1,5,8,9,2,0,4,0,0,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step57043 : Forces 13 101 10 [1,5,8,0,2,9,4,0,0,0,7,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step57044 : Forces 13 101 10 [1,5,8,0,2,0,4,9,0,0,7,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step175861 : Forces 13 101 12 [1,5,8,0,2,0,4,0,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175862 : Forces 13 101 12 [1,5,8,11,2,0,4,0,9,0,7,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step175863 : Forces 13 101 12 [1,5,8,0,2,11,4,0,9,0,7,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step263844 : Forces 13 101 13 [1,5,8,0,2,0,4,11,9,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263845 : Forces 13 101 13 [1,5,8,12,2,0,4,11,9,0,7,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step263846 : Forces 13 101 13 [1,5,8,0,2,12,4,11,9,0,7,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step444863 : Forces 13 101 17 [1,5,8,0,2,0,4,11,9,12,7,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444864 : Forces 13 101 17 [1,5,8,16,2,0,4,11,9,12,7,3] [] Required := by
  refine collision 1 5 8 12 31 ?_
  decide +kernel

theorem step444865 : Forces 13 101 17 [1,5,8,0,2,16,4,11,9,12,7,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step433164 : Forces 13 101 16 [1,5,8,0,2,0,4,11,9,12,7,3] [] Required := by
  refine splitGap ?_ step444863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444864⟩, True.intro⟩, step444865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406398 : Forces 13 101 15 [1,5,8,0,2,0,4,11,9,12,7,3] [] Required := by
  refine advance 6 8 ?_ step433164
  decide +kernel

theorem step353988 : Forces 13 101 14 [1,5,8,0,2,0,4,11,9,12,7,3] [] Required := by
  refine advance 0 3 ?_ step406398
  decide +kernel

theorem step263847 : Forces 13 101 13 [1,5,8,0,2,0,4,11,9,12,7,3] [] Required := by
  refine advance 1 3 ?_ step353988
  decide +kernel

theorem step175864 : Forces 13 101 12 [1,5,8,0,2,0,4,11,9,0,7,3] [] Required := by
  refine splitGap ?_ step263844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263845⟩, True.intro⟩, step263846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263848 : Forces 13 101 13 [1,5,8,0,2,0,4,0,9,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step263849 : Forces 13 101 13 [1,5,8,12,2,0,4,0,9,11,7,3] [] Required := by
  refine collision 1 5 8 11 27 ?_
  decide +kernel

theorem step263850 : Forces 13 101 13 [1,5,8,0,2,12,4,0,9,11,7,3] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step263851 : Forces 13 101 13 [1,5,8,0,2,0,4,12,9,11,7,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step175865 : Forces 13 101 12 [1,5,8,0,2,0,4,0,9,11,7,3] [] Required := by
  refine splitGap ?_ step263848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263849⟩, True.intro⟩, step263850⟩, True.intro⟩, step263851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109186 : Forces 13 101 11 [1,5,8,0,2,0,4,0,9,0,7,3] [] Required := by
  refine splitGap ?_ step175861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175862⟩, True.intro⟩, step175863⟩, True.intro⟩, step175864⟩, True.intro⟩, step175865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57045 : Forces 13 101 10 [1,5,8,0,2,0,4,0,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step109186
  decide +kernel

theorem step175866 : Forces 13 101 12 [1,5,8,0,2,0,4,0,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step175867 : Forces 13 101 12 [1,5,8,11,2,0,4,0,0,9,7,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step175868 : Forces 13 101 12 [1,5,8,0,2,11,4,0,0,9,7,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step263852 : Forces 13 101 13 [1,5,8,0,2,0,4,11,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step263853 : Forces 13 101 13 [1,5,8,12,2,0,4,11,0,9,7,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step263854 : Forces 13 101 13 [1,5,8,0,2,12,4,11,0,9,7,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step449341 : Forces 13 101 18 [1,5,8,0,2,0,4,11,12,9,7,3] [17] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step449342 : Forces 13 101 18 [1,5,8,17,2,0,4,11,12,9,7,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step449343 : Forces 13 101 18 [1,5,8,0,2,17,4,11,12,9,7,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step444866 : Forces 13 101 17 [1,5,8,0,2,0,4,11,12,9,7,3] [] Required := by
  refine splitGap ?_ step449341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449342⟩, True.intro⟩, step449343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433165 : Forces 13 101 16 [1,5,8,0,2,0,4,11,12,9,7,3] [] Required := by
  refine advance 9 11 ?_ step444866
  decide +kernel

theorem step406399 : Forces 13 101 15 [1,5,8,0,2,0,4,11,12,9,7,3] [] Required := by
  refine advance 6 8 ?_ step433165
  decide +kernel

theorem step353989 : Forces 13 101 14 [1,5,8,0,2,0,4,11,12,9,7,3] [] Required := by
  refine advance 0 3 ?_ step406399
  decide +kernel

theorem step263855 : Forces 13 101 13 [1,5,8,0,2,0,4,11,12,9,7,3] [] Required := by
  refine advance 1 3 ?_ step353989
  decide +kernel

theorem step175869 : Forces 13 101 12 [1,5,8,0,2,0,4,11,0,9,7,3] [] Required := by
  refine splitGap ?_ step263852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263853⟩, True.intro⟩, step263854⟩, True.intro⟩, True.intro⟩, step263855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263856 : Forces 13 101 13 [1,5,8,0,2,0,4,0,11,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step263857 : Forces 13 101 13 [1,5,8,12,2,0,4,0,11,9,7,3] [] Required := by
  refine collision 1 5 8 11 27 ?_
  decide +kernel

theorem step263858 : Forces 13 101 13 [1,5,8,0,2,12,4,0,11,9,7,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step263859 : Forces 13 101 13 [1,5,8,0,2,0,4,12,11,9,7,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step175870 : Forces 13 101 12 [1,5,8,0,2,0,4,0,11,9,7,3] [] Required := by
  refine splitGap ?_ step263856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263857⟩, True.intro⟩, step263858⟩, True.intro⟩, step263859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109187 : Forces 13 101 11 [1,5,8,0,2,0,4,0,0,9,7,3] [] Required := by
  refine splitGap ?_ step175866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175867⟩, True.intro⟩, step175868⟩, True.intro⟩, step175869⟩, step175870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57046 : Forces 13 101 10 [1,5,8,0,2,0,4,0,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step109187
  decide +kernel

theorem step25963 : Forces 13 101 9 [1,5,8,0,2,0,4,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step57041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57042⟩, True.intro⟩, step57043⟩, True.intro⟩, step57044⟩, step57045⟩, step57046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25964 : Forces 13 101 9 [1,5,0,8,2,0,4,0,0,0,7,3] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step25965 : Forces 13 101 9 [1,5,0,0,2,8,4,0,0,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step57047 : Forces 13 101 10 [1,5,0,0,2,0,4,8,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175871 : Forces 13 101 12 [1,5,9,0,2,0,4,8,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175872 : Forces 13 101 12 [1,5,9,11,2,0,4,8,0,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step175873 : Forces 13 101 12 [1,5,9,0,2,11,4,8,0,0,7,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step353990 : Forces 13 101 14 [1,5,9,0,2,0,4,8,11,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step353991 : Forces 13 101 14 [1,5,9,13,2,0,4,8,11,0,7,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step353992 : Forces 13 101 14 [1,5,9,0,2,13,4,8,11,0,7,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step353993 : Forces 13 101 14 [1,5,9,0,2,0,4,8,11,13,7,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step263860 : Forces 13 101 13 [1,5,9,0,2,0,4,8,11,0,7,3] [] Required := by
  refine splitGap ?_ step353990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353991⟩, True.intro⟩, step353992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175874 : Forces 13 101 12 [1,5,9,0,2,0,4,8,11,0,7,3] [] Required := by
  refine advance 6 8 ?_ step263860
  decide +kernel

theorem step353994 : Forces 13 101 14 [1,5,9,0,2,0,4,8,0,11,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step353995 : Forces 13 101 14 [1,5,9,13,2,0,4,8,0,11,7,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step353996 : Forces 13 101 14 [1,5,9,0,2,13,4,8,0,11,7,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step353997 : Forces 13 101 14 [1,5,9,0,2,0,4,8,13,11,7,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step263861 : Forces 13 101 13 [1,5,9,0,2,0,4,8,0,11,7,3] [] Required := by
  refine splitGap ?_ step353994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353995⟩, True.intro⟩, step353996⟩, True.intro⟩, True.intro⟩, step353997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175875 : Forces 13 101 12 [1,5,9,0,2,0,4,8,0,11,7,3] [] Required := by
  refine advance 6 8 ?_ step263861
  decide +kernel

theorem step109188 : Forces 13 101 11 [1,5,9,0,2,0,4,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step175871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175872⟩, True.intro⟩, step175873⟩, True.intro⟩, True.intro⟩, step175874⟩, step175875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57048 : Forces 13 101 10 [1,5,9,0,2,0,4,8,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step109188
  decide +kernel

theorem step57049 : Forces 13 101 10 [1,5,0,9,2,0,4,8,0,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x1964b4a0524e448314418834518828c2),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step57050 : Forces 13 101 10 [1,5,0,0,2,9,4,8,0,0,7,3] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0524e25261292913c618830c2),(1072,p 0x32a92940d1c318818c2),(714,p 0x32992940b1c318818c2),(1071,p 0x4a52)] ?_
  decide +kernel

theorem step57051 : Forces 13 101 10 [1,5,0,0,2,0,4,8,9,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step175876 : Forces 13 101 12 [1,5,0,0,2,0,4,8,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175877 : Forces 13 101 12 [1,5,11,0,2,0,4,8,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step175878 : Forces 13 101 12 [1,5,0,11,2,0,4,8,0,9,7,3] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step175879 : Forces 13 101 12 [1,5,0,0,2,11,4,8,0,9,7,3] [] Required := by
  refine priced 10003 [(417,p 0x64c4a0524e252612929134618830c2),(833,p 0xa92940d1c318818c2),(833,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step175880 : Forces 13 101 12 [1,5,0,0,2,0,4,8,11,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step109189 : Forces 13 101 11 [1,5,0,0,2,0,4,8,0,9,7,3] [] Required := by
  refine splitGap ?_ step175876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175877⟩, step175878⟩, True.intro⟩, step175879⟩, True.intro⟩, True.intro⟩, step175880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57052 : Forces 13 101 10 [1,5,0,0,2,0,4,8,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step109189
  decide +kernel

theorem step25966 : Forces 13 101 9 [1,5,0,0,2,0,4,8,0,0,7,3] [] Required := by
  refine splitGap ?_ step57047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57048⟩, step57049⟩, True.intro⟩, step57050⟩, True.intro⟩, True.intro⟩, step57051⟩, step57052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57053 : Forces 13 101 10 [1,5,0,0,2,0,4,0,8,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175881 : Forces 13 101 12 [1,5,9,0,2,0,4,0,8,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175882 : Forces 13 101 12 [1,5,9,11,2,0,4,0,8,0,7,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step175883 : Forces 13 101 12 [1,5,9,0,2,11,4,0,8,0,7,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step175884 : Forces 13 101 12 [1,5,9,0,2,0,4,11,8,0,7,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step263862 : Forces 13 101 13 [1,5,9,0,2,0,4,0,8,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step263863 : Forces 13 101 13 [1,5,9,12,2,0,4,0,8,11,7,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step263864 : Forces 13 101 13 [1,5,9,0,2,12,4,0,8,11,7,3] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step263865 : Forces 13 101 13 [1,5,9,0,2,0,4,12,8,11,7,3] [] Required := by
  refine priced 10 [(1,p 0x4c931478a41852082902)] ?_
  decide +kernel

theorem step175885 : Forces 13 101 12 [1,5,9,0,2,0,4,0,8,11,7,3] [] Required := by
  refine splitGap ?_ step263862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263863⟩, True.intro⟩, step263864⟩, True.intro⟩, step263865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109190 : Forces 13 101 11 [1,5,9,0,2,0,4,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step175881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175882⟩, True.intro⟩, step175883⟩, True.intro⟩, step175884⟩, True.intro⟩, step175885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57054 : Forces 13 101 10 [1,5,9,0,2,0,4,0,8,0,7,3] [] Required := by
  refine advance 10 12 ?_ step109190
  decide +kernel

theorem step57055 : Forces 13 101 10 [1,5,0,9,2,0,4,0,8,0,7,3] [] Required := by
  refine priced 10003 [(526,p 0x19314932520e4c9314398834518828c2),(527,p 0x1931492a4a0e44831439882c518828c2),(1052,p 0x5294)] ?_
  decide +kernel

theorem step57056 : Forces 13 101 10 [1,5,0,0,2,9,4,0,8,0,7,3] [] Required := by
  refine priced 10002 [(364,p 0x19314932620e29061482913c718838c2),(181,p 0x1931492a520e250612828f34518828c2),(182,p 0x64a524990838b1c318818c2),(546,p 0x64a524890838b1c318818c2),(182,p 0xc528890838b1c318818c2)] ?_
  decide +kernel

theorem step57057 : Forces 13 101 10 [1,5,0,0,2,0,4,9,8,0,7,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step175886 : Forces 13 101 12 [1,5,0,0,2,0,4,0,8,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175887 : Forces 13 101 12 [1,5,11,0,2,0,4,0,8,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step263866 : Forces 13 101 13 [1,5,0,11,2,0,4,0,8,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step263867 : Forces 13 101 13 [1,5,12,11,2,0,4,0,8,9,7,3] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step263868 : Forces 13 101 13 [1,5,0,11,2,12,4,0,8,9,7,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step263869 : Forces 13 101 13 [1,5,0,11,2,0,4,12,8,9,7,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step175888 : Forces 13 101 12 [1,5,0,11,2,0,4,0,8,9,7,3] [] Required := by
  refine splitGap ?_ step263866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263867⟩, True.intro⟩, True.intro⟩, step263868⟩, True.intro⟩, step263869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175889 : Forces 13 101 12 [1,5,0,0,2,11,4,0,8,9,7,3] [] Required := by
  refine collision 4 7 8 10 17 ?_
  decide +kernel

theorem step175890 : Forces 13 101 12 [1,5,0,0,2,0,4,11,8,9,7,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step109191 : Forces 13 101 11 [1,5,0,0,2,0,4,0,8,9,7,3] [] Required := by
  refine splitGap ?_ step175886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175887⟩, step175888⟩, True.intro⟩, step175889⟩, True.intro⟩, step175890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57058 : Forces 13 101 10 [1,5,0,0,2,0,4,0,8,9,7,3] [] Required := by
  refine advance 10 12 ?_ step109191
  decide +kernel

theorem step25967 : Forces 13 101 9 [1,5,0,0,2,0,4,0,8,0,7,3] [] Required := by
  refine splitGap ?_ step57053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57054⟩, step57055⟩, True.intro⟩, step57056⟩, True.intro⟩, step57057⟩, True.intro⟩, step57058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57059 : Forces 13 101 10 [1,5,0,0,2,0,4,0,0,8,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step57060 : Forces 13 101 10 [1,5,9,0,2,0,4,0,0,8,7,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step57061 : Forces 13 101 10 [1,5,0,9,2,0,4,0,0,8,7,3] [] Required := by
  refine priced 10000 [(833,p 0xcae520e44831439882c518828c2),(278,p 0xcaa4a0e44831439882c518828c2),(556,p 0x1321081a318a)] ?_
  decide +kernel

theorem step57062 : Forces 13 101 10 [1,5,0,0,2,9,4,0,0,8,7,3] [] Required := by
  refine collision 4 7 9 11 15 ?_
  decide +kernel

theorem step175891 : Forces 13 101 12 [1,5,0,0,2,0,4,9,0,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step263870 : Forces 13 101 13 [1,5,11,0,2,0,4,9,0,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step263871 : Forces 13 101 13 [1,5,11,12,2,0,4,9,0,8,7,3] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step263872 : Forces 13 101 13 [1,5,11,0,2,12,4,9,0,8,7,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step263873 : Forces 13 101 13 [1,5,11,0,2,0,4,9,12,8,7,3] [] Required := by
  refine priced 10 [(1,p 0x4c931478a41852082902)] ?_
  decide +kernel

theorem step175892 : Forces 13 101 12 [1,5,11,0,2,0,4,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step263870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263871⟩, True.intro⟩, step263872⟩, True.intro⟩, True.intro⟩, step263873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175893 : Forces 13 101 12 [1,5,0,11,2,0,4,9,0,8,7,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step175894 : Forces 13 101 12 [1,5,0,0,2,11,4,9,0,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step175895 : Forces 13 101 12 [1,5,0,0,2,0,4,9,11,8,7,3] [] Required := by
  refine priced 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] ?_
  decide +kernel

theorem step109192 : Forces 13 101 11 [1,5,0,0,2,0,4,9,0,8,7,3] [] Required := by
  refine splitGap ?_ step175891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175892⟩, step175893⟩, True.intro⟩, step175894⟩, True.intro⟩, True.intro⟩, step175895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57063 : Forces 13 101 10 [1,5,0,0,2,0,4,9,0,8,7,3] [] Required := by
  refine advance 10 12 ?_ step109192
  decide +kernel

theorem step175896 : Forces 13 101 12 [1,5,0,0,2,0,4,0,9,8,7,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175897 : Forces 13 101 12 [1,5,11,0,2,0,4,0,9,8,7,3] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step263874 : Forces 13 101 13 [1,5,0,11,2,0,4,0,9,8,7,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step263875 : Forces 13 101 13 [1,5,12,11,2,0,4,0,9,8,7,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step263876 : Forces 13 101 13 [1,5,0,11,2,12,4,0,9,8,7,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step263877 : Forces 13 101 13 [1,5,0,11,2,0,4,12,9,8,7,3] [] Required := by
  refine priced 9997 [(241,p 0x4c8314418834518828c2),(602,p 0x44831441882c518828c2),(241,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step175898 : Forces 13 101 12 [1,5,0,11,2,0,4,0,9,8,7,3] [] Required := by
  refine splitGap ?_ step263874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263875⟩, True.intro⟩, True.intro⟩, step263876⟩, True.intro⟩, step263877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175899 : Forces 13 101 12 [1,5,0,0,2,11,4,0,9,8,7,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step175900 : Forces 13 101 12 [1,5,0,0,2,0,4,11,9,8,7,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step109193 : Forces 13 101 11 [1,5,0,0,2,0,4,0,9,8,7,3] [] Required := by
  refine splitGap ?_ step175896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175897⟩, step175898⟩, True.intro⟩, step175899⟩, True.intro⟩, step175900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57064 : Forces 13 101 10 [1,5,0,0,2,0,4,0,9,8,7,3] [] Required := by
  refine advance 10 12 ?_ step109193
  decide +kernel

theorem step25968 : Forces 13 101 9 [1,5,0,0,2,0,4,0,0,8,7,3] [] Required := by
  refine splitGap ?_ step57059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57060⟩, step57061⟩, True.intro⟩, step57062⟩, True.intro⟩, step57063⟩, step57064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11762 : Forces 13 101 8 [1,5,0,0,2,0,4,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step25962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25963⟩, step25964⟩, True.intro⟩, step25965⟩, True.intro⟩, step25966⟩, step25967⟩, step25968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4974 : Forces 13 101 7 [1,0,5,0,2,0,4,0,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f1483162882),(1,p 0x196594c941c88e628d1083122082),(1,p 0x6594d321071e318a14840e1882)] ?_
  decide +kernel

theorem step25969 : Forces 13 101 9 [1,6,5,0,2,0,4,0,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step25970 : Forces 13 101 9 [1,6,5,8,2,0,4,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step25971 : Forces 13 101 9 [1,6,5,0,2,8,4,0,0,0,0,3] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step25972 : Forces 13 101 9 [1,6,5,0,2,0,4,8,0,0,0,3] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step57065 : Forces 13 101 10 [1,6,5,0,2,0,4,0,8,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step57066 : Forces 13 101 10 [1,6,5,9,2,0,4,0,8,0,0,3] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step57067 : Forces 13 101 10 [1,6,5,0,2,9,4,0,8,0,0,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step57068 : Forces 13 101 10 [1,6,5,0,2,0,4,9,8,0,0,3] [] Required := by
  refine priced 11 [(1,p 0x32c98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step57069 : Forces 13 101 10 [1,6,5,0,2,0,4,0,8,9,0,3] [] Required := by
  refine priced 11 [(1,p 0x3262d431692a520e44831468a41852082902),(1,p 0x3262d42d6926420e3c73142908)] ?_
  decide +kernel

theorem step57070 : Forces 13 101 10 [1,6,5,0,2,0,4,0,8,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step25973 : Forces 13 101 9 [1,6,5,0,2,0,4,0,8,0,0,3] [] Required := by
  refine splitGap ?_ step57065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57066⟩, True.intro⟩, step57067⟩, True.intro⟩, step57068⟩, True.intro⟩, step57069⟩, step57070⟩, True.intro⟩
  decide +kernel

theorem step25974 : Forces 13 101 9 [1,6,5,0,2,0,4,0,0,8,0,3] [] Required := by
  refine priced 11 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa6420e3c73142908)] ?_
  decide +kernel

theorem step25975 : Forces 13 101 9 [1,6,5,0,2,0,4,0,0,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step11763 : Forces 13 101 8 [1,6,5,0,2,0,4,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step25969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25970⟩, True.intro⟩, step25971⟩, True.intro⟩, step25972⟩, step25973⟩, step25974⟩, step25975⟩, True.intro⟩
  decide +kernel

theorem step4975 : Forces 13 101 7 [1,6,5,0,2,0,4,0,0,0,0,3] [] Required := by
  refine advance 0 2 ?_ step11763
  decide +kernel

theorem step4976 : Forces 13 101 7 [1,0,5,6,2,0,4,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x659659250726418a1cc4162882),(1,p 0x659653250722398a18c4122082),(1,p 0x32ca6990838f18c50e1882)] ?_
  decide +kernel

theorem step4977 : Forces 13 101 7 [1,0,5,0,2,6,4,0,0,0,0,3] [] Required := by
  refine priced 40 [(2,p 0xcb2cb2620e290614828f1c831e3882),(1,p 0x32caa990838b14830e1882),(1,p 0xcb2aa6420e14840e1882),(1,p 0x32ca6421014840e1882),(1,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step4978 : Forces 13 101 7 [1,0,5,0,2,0,4,6,0,0,0,3] [] Required := by
  refine priced 5001 [(345,p 0xcb2c96940a49c890628d1483162882),(43,p 0xcb2b94940949c890628b1483162882),(388,p 0xcb2a92940949c890628b14830e1882),(86,p 0x65525290e1882)] ?_
  decide +kernel

theorem step4979 : Forces 13 101 7 [1,0,5,0,2,0,4,0,6,0,0,3] [] Required := by
  refine priced 9999 [(526,p 0xcb262925ca41c992628f1883162882),(1053,p 0xcb25a924c941c78e628b14830e1882),(789,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4980 : Forces 13 101 7 [1,0,5,0,2,0,4,0,0,6,0,3] [] Required := by
  refine priced 10001 [(313,p 0xc98b51964b41c890628f1883162882),(312,p 0xc98b5195ca41c890628d1483162882),(1250,p 0xc98b5154c841c78e628b10830e1882)] ?_
  decide +kernel

theorem step11764 : Forces 13 101 8 [1,0,5,0,2,0,4,0,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step109194 : Forces 13 101 11 [1,7,5,0,2,0,4,0,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step109195 : Forces 13 101 11 [1,7,5,10,2,0,4,0,0,0,6,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step109196 : Forces 13 101 11 [1,7,5,0,2,10,4,0,0,0,6,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step175901 : Forces 13 101 12 [1,7,5,0,2,0,4,10,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175902 : Forces 13 101 12 [1,7,5,11,2,0,4,10,0,0,6,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step175903 : Forces 13 101 12 [1,7,5,0,2,11,4,10,0,0,6,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step433166 : Forces 13 101 16 [1,7,5,0,2,0,4,10,11,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step433167 : Forces 13 101 16 [1,7,5,15,2,0,4,10,11,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x64c52452904473143188)] ?_
  decide +kernel

theorem step433168 : Forces 13 101 16 [1,7,5,0,2,15,4,10,11,0,6,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step433169 : Forces 13 101 16 [1,7,5,0,2,0,4,10,11,15,6,3] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step406400 : Forces 13 101 15 [1,7,5,0,2,0,4,10,11,0,6,3] [] Required := by
  refine splitGap ?_ step433166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433167⟩, True.intro⟩, step433168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353998 : Forces 13 101 14 [1,7,5,0,2,0,4,10,11,0,6,3] [] Required := by
  refine advance 6 8 ?_ step406400
  decide +kernel

theorem step263878 : Forces 13 101 13 [1,7,5,0,2,0,4,10,11,0,6,3] [] Required := by
  refine advance 0 3 ?_ step353998
  decide +kernel

theorem step175904 : Forces 13 101 12 [1,7,5,0,2,0,4,10,11,0,6,3] [] Required := by
  refine advance 1 3 ?_ step263878
  decide +kernel

theorem step433170 : Forces 13 101 16 [1,7,5,0,2,0,4,10,0,11,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step433171 : Forces 13 101 16 [1,7,5,15,2,0,4,10,0,11,6,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step433172 : Forces 13 101 16 [1,7,5,0,2,15,4,10,0,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step444867 : Forces 13 101 17 [1,7,5,0,2,0,4,10,15,11,6,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444868 : Forces 13 101 17 [1,7,5,16,2,0,4,10,15,11,6,3] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step444869 : Forces 13 101 17 [1,7,5,0,2,16,4,10,15,11,6,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step433173 : Forces 13 101 16 [1,7,5,0,2,0,4,10,15,11,6,3] [] Required := by
  refine splitGap ?_ step444867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444868⟩, True.intro⟩, step444869⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406401 : Forces 13 101 15 [1,7,5,0,2,0,4,10,0,11,6,3] [] Required := by
  refine splitGap ?_ step433170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433171⟩, True.intro⟩, step433172⟩, True.intro⟩, True.intro⟩, step433173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353999 : Forces 13 101 14 [1,7,5,0,2,0,4,10,0,11,6,3] [] Required := by
  refine advance 6 8 ?_ step406401
  decide +kernel

theorem step263879 : Forces 13 101 13 [1,7,5,0,2,0,4,10,0,11,6,3] [] Required := by
  refine advance 0 3 ?_ step353999
  decide +kernel

theorem step175905 : Forces 13 101 12 [1,7,5,0,2,0,4,10,0,11,6,3] [] Required := by
  refine advance 1 3 ?_ step263879
  decide +kernel

theorem step109197 : Forces 13 101 11 [1,7,5,0,2,0,4,10,0,0,6,3] [] Required := by
  refine splitGap ?_ step175901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175902⟩, True.intro⟩, step175903⟩, True.intro⟩, True.intro⟩, step175904⟩, step175905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175906 : Forces 13 101 12 [1,7,5,0,2,0,4,0,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175907 : Forces 13 101 12 [1,7,5,11,2,0,4,0,10,0,6,3] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step175908 : Forces 13 101 12 [1,7,5,0,2,11,4,0,10,0,6,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step406402 : Forces 13 101 15 [1,7,5,0,2,0,4,11,10,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step406403 : Forces 13 101 15 [1,7,5,14,2,0,4,11,10,0,6,3] [] Required := by
  refine collision 2 5 7 9 21 ?_
  decide +kernel

theorem step449344 : Forces 13 101 18 [1,7,5,0,2,14,4,11,10,0,6,3] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449345 : Forces 13 101 18 [1,7,5,17,2,14,4,11,10,0,6,3] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step450887 : Forces 13 101 20 [1,7,5,0,2,14,4,11,10,17,6,3] [19] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450888 : Forces 13 101 20 [1,7,5,19,2,14,4,11,10,17,6,3] [] Required := by
  refine collision 2 5 9 12 26 ?_
  decide +kernel

theorem step450515 : Forces 13 101 19 [1,7,5,0,2,14,4,11,10,17,6,3] [] Required := by
  refine splitGap ?_ step450887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449346 : Forces 13 101 18 [1,7,5,0,2,14,4,11,10,17,6,3] [] Required := by
  refine advance 5 7 ?_ step450515
  decide +kernel

theorem step444870 : Forces 13 101 17 [1,7,5,0,2,14,4,11,10,0,6,3] [] Required := by
  refine splitGap ?_ step449344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433174 : Forces 13 101 16 [1,7,5,0,2,14,4,11,10,0,6,3] [] Required := by
  refine advance 4 6 ?_ step444870
  decide +kernel

theorem step406404 : Forces 13 101 15 [1,7,5,0,2,14,4,11,10,0,6,3] [] Required := by
  refine advance 6 8 ?_ step433174
  decide +kernel

theorem step444871 : Forces 13 101 17 [1,7,5,0,2,0,4,11,10,14,6,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444872 : Forces 13 101 17 [1,7,5,16,2,0,4,11,10,14,6,3] [] Required := by
  refine collision 2 5 9 12 23 ?_
  decide +kernel

theorem step444873 : Forces 13 101 17 [1,7,5,0,2,16,4,11,10,14,6,3] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step433175 : Forces 13 101 16 [1,7,5,0,2,0,4,11,10,14,6,3] [] Required := by
  refine splitGap ?_ step444871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444872⟩, True.intro⟩, step444873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406405 : Forces 13 101 15 [1,7,5,0,2,0,4,11,10,14,6,3] [] Required := by
  refine advance 6 8 ?_ step433175
  decide +kernel

theorem step354000 : Forces 13 101 14 [1,7,5,0,2,0,4,11,10,0,6,3] [] Required := by
  refine splitGap ?_ step406402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406403⟩, True.intro⟩, step406404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263880 : Forces 13 101 13 [1,7,5,0,2,0,4,11,10,0,6,3] [] Required := by
  refine advance 0 3 ?_ step354000
  decide +kernel

theorem step175909 : Forces 13 101 12 [1,7,5,0,2,0,4,11,10,0,6,3] [] Required := by
  refine advance 1 3 ?_ step263880
  decide +kernel

theorem step175910 : Forces 13 101 12 [1,7,5,0,2,0,4,0,10,11,6,3] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step109198 : Forces 13 101 11 [1,7,5,0,2,0,4,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step175906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175907⟩, True.intro⟩, step175908⟩, True.intro⟩, step175909⟩, True.intro⟩, step175910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175911 : Forces 13 101 12 [1,7,5,0,2,0,4,0,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step175912 : Forces 13 101 12 [1,7,5,11,2,0,4,0,0,10,6,3] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step175913 : Forces 13 101 12 [1,7,5,0,2,11,4,0,0,10,6,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step406406 : Forces 13 101 15 [1,7,5,0,2,0,4,11,0,10,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step406407 : Forces 13 101 15 [1,7,5,14,2,0,4,11,0,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step406408 : Forces 13 101 15 [1,7,5,0,2,14,4,11,0,10,6,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step449347 : Forces 13 101 18 [1,7,5,0,2,0,4,11,14,10,6,3] [17] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step449348 : Forces 13 101 18 [1,7,5,17,2,0,4,11,14,10,6,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step449349 : Forces 13 101 18 [1,7,5,0,2,17,4,11,14,10,6,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step444874 : Forces 13 101 17 [1,7,5,0,2,0,4,11,14,10,6,3] [] Required := by
  refine splitGap ?_ step449347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449348⟩, True.intro⟩, step449349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433176 : Forces 13 101 16 [1,7,5,0,2,0,4,11,14,10,6,3] [] Required := by
  refine advance 9 11 ?_ step444874
  decide +kernel

theorem step406409 : Forces 13 101 15 [1,7,5,0,2,0,4,11,14,10,6,3] [] Required := by
  refine advance 6 8 ?_ step433176
  decide +kernel

theorem step354001 : Forces 13 101 14 [1,7,5,0,2,0,4,11,0,10,6,3] [] Required := by
  refine splitGap ?_ step406406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406407⟩, True.intro⟩, step406408⟩, True.intro⟩, True.intro⟩, step406409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263881 : Forces 13 101 13 [1,7,5,0,2,0,4,11,0,10,6,3] [] Required := by
  refine advance 0 3 ?_ step354001
  decide +kernel

theorem step175914 : Forces 13 101 12 [1,7,5,0,2,0,4,11,0,10,6,3] [] Required := by
  refine advance 1 3 ?_ step263881
  decide +kernel

theorem step175915 : Forces 13 101 12 [1,7,5,0,2,0,4,0,11,10,6,3] [] Required := by
  refine priced 4 [(1,p 0x992838f1cc5162906)] ?_
  decide +kernel

theorem step109199 : Forces 13 101 11 [1,7,5,0,2,0,4,0,0,10,6,3] [] Required := by
  refine splitGap ?_ step175911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175912⟩, True.intro⟩, step175913⟩, True.intro⟩, step175914⟩, step175915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57071 : Forces 13 101 10 [1,7,5,0,2,0,4,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step109194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109195⟩, True.intro⟩, step109196⟩, True.intro⟩, step109197⟩, step109198⟩, step109199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25976 : Forces 13 101 9 [1,7,5,0,2,0,4,0,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step57071
  decide +kernel

theorem step11765 : Forces 13 101 8 [1,7,5,0,2,0,4,0,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step25976
  decide +kernel

theorem step11766 : Forces 13 101 8 [1,0,5,7,2,0,4,0,0,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11767 : Forces 13 101 8 [1,0,5,0,2,7,4,0,0,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step25977 : Forces 13 101 9 [1,0,5,0,2,0,4,7,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step25978 : Forces 13 101 9 [1,8,5,0,2,0,4,7,0,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step25979 : Forces 13 101 9 [1,0,5,8,2,0,4,7,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step25980 : Forces 13 101 9 [1,0,5,0,2,8,4,7,0,0,6,3] [] Required := by
  refine priced 9997 [(636,p 0x1964c4a0624e25261292911c83162882),(91,p 0x6592d2812938f1883162882),(182,p 0x32992940b14830e1882),(1091,p 0x294a0a1082)] ?_
  decide +kernel

theorem step25981 : Forces 13 101 9 [1,0,5,0,2,0,4,7,8,0,6,3] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c99262911883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step25982 : Forces 13 101 9 [1,0,5,0,2,0,4,7,0,8,6,3] [] Required := by
  refine priced 10002 [(444,p 0xc98940c49c99262911c83162882),(223,p 0xc98940b49c890628f1883162882),(444,p 0x5494a088e628b14830e1882),(1445,p 0xa1082)] ?_
  decide +kernel

theorem step11768 : Forces 13 101 8 [1,0,5,0,2,0,4,7,0,0,6,3] [] Required := by
  refine splitGap ?_ step25977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25978⟩, True.intro⟩, step25979⟩, True.intro⟩, step25980⟩, True.intro⟩, True.intro⟩, step25981⟩, step25982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25983 : Forces 13 101 9 [1,0,5,0,2,0,4,0,7,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step25984 : Forces 13 101 9 [1,8,5,0,2,0,4,0,7,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step25985 : Forces 13 101 9 [1,0,5,8,2,0,4,0,7,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step25986 : Forces 13 101 9 [1,0,5,0,2,8,4,0,7,0,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e210610828f14830e1882),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step25987 : Forces 13 101 9 [1,0,5,0,2,0,4,8,7,0,6,3] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c99262911883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step25988 : Forces 13 101 9 [1,0,5,0,2,0,4,0,7,8,6,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step11769 : Forces 13 101 8 [1,0,5,0,2,0,4,0,7,0,6,3] [] Required := by
  refine splitGap ?_ step25983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25984⟩, True.intro⟩, step25985⟩, True.intro⟩, step25986⟩, True.intro⟩, step25987⟩, True.intro⟩, step25988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25989 : Forces 13 101 9 [1,0,5,0,2,0,4,0,0,7,6,3] [8] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step25990 : Forces 13 101 9 [1,8,5,0,2,0,4,0,0,7,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step25991 : Forces 13 101 9 [1,0,5,8,2,0,4,0,0,7,6,3] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step25992 : Forces 13 101 9 [1,0,5,0,2,8,4,0,0,7,6,3] [] Required := by
  refine priced 10000 [(357,p 0xcb2520e250610828f1c83122082),(357,p 0xcae4a0e250610828f1c83122082),(1429,p 0x2a890838910830e1882)] ?_
  decide +kernel

theorem step109200 : Forces 13 101 11 [1,0,5,0,2,0,4,8,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step109201 : Forces 13 101 11 [1,10,5,0,2,0,4,8,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step109202 : Forces 13 101 11 [1,0,5,10,2,0,4,8,0,7,6,3] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step109203 : Forces 13 101 11 [1,0,5,0,2,10,4,8,0,7,6,3] [] Required := by
  refine collision 4 7 9 12 16 ?_
  decide +kernel

theorem step109204 : Forces 13 101 11 [1,0,5,0,2,0,4,8,10,7,6,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step57072 : Forces 13 101 10 [1,0,5,0,2,0,4,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step109200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109201⟩, True.intro⟩, step109202⟩, True.intro⟩, step109203⟩, True.intro⟩, True.intro⟩, step109204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25993 : Forces 13 101 9 [1,0,5,0,2,0,4,8,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step57072
  decide +kernel

theorem step25994 : Forces 13 101 9 [1,0,5,0,2,0,4,0,8,7,6,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step11770 : Forces 13 101 8 [1,0,5,0,2,0,4,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step25989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25990⟩, True.intro⟩, step25991⟩, True.intro⟩, step25992⟩, True.intro⟩, step25993⟩, step25994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4981 : Forces 13 101 7 [1,0,5,0,2,0,4,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step11764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11765⟩, True.intro⟩, step11766⟩, True.intro⟩, step11767⟩, True.intro⟩, step11768⟩, step11769⟩, step11770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1825 : Forces 13 101 6 [1,0,5,0,2,0,4,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step4974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4975⟩, True.intro⟩, step4976⟩, True.intro⟩, step4977⟩, True.intro⟩, step4978⟩, step4979⟩, step4980⟩, step4981⟩, True.intro⟩
  decide +kernel

theorem step1826 : Forces 13 101 6 [1,0,0,5,2,0,4,0,0,0,0,3] [] Required := by
  refine priced 9999 [(329,p 0x1965964a41c89062883106962882),(66,p 0x1965964941c89062883105962882),(263,p 0x1965964941c89062873105962882),(66,p 0x1965954941c89062873105962882),(197,p 0x1965954941c88e62873105962882),(197,p 0x196594c941c88e62873105922082),(724,p 0x32aa6421018c60a1082)] ?_
  decide +kernel

theorem step1827 : Forces 13 101 6 [1,0,0,0,2,5,4,0,0,0,0,3] [] Required := by
  refine priced 20 [(1,p 0x1965964941c4a0c25051e69a3082),(1,p 0xcb2ca6420e21061a48e1882),(1,p 0xcb2aa6420e21061a38e1882),(1,p 0x6554c842038a1082)] ?_
  decide +kernel

theorem step1828 : Forces 13 101 6 [1,0,0,0,2,0,4,5,0,0,0,3] [] Required := by
  refine priced 9998 [(238,p 0x19659312818939324c52289e3882),(476,p 0x19659312818939324c5226962882),(1429,p 0x64a52838a1082)] ?_
  decide +kernel

end Pure13L101
