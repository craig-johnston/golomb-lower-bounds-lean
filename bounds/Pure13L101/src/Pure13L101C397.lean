import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step111830 : Forces 13 101 11 [1,5,0,0,8,0,2,9,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step267306 : Forces 13 101 13 [1,5,10,0,8,0,2,9,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step356925 : Forces 13 101 14 [1,5,10,12,8,0,2,9,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step356926 : Forces 13 101 14 [1,5,10,12,8,13,2,9,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step356927 : Forces 13 101 14 [1,5,10,12,8,0,2,9,13,0,4,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step356928 : Forces 13 101 14 [1,5,10,12,8,0,2,9,0,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267307 : Forces 13 101 13 [1,5,10,12,8,0,2,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step356925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356926⟩, True.intro⟩, True.intro⟩, step356927⟩, step356928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267308 : Forces 13 101 13 [1,5,10,0,8,12,2,9,0,0,4,3] [] Required := by
  refine priced 5 [(1,p 0xca64a502527162106),(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step356929 : Forces 13 101 14 [1,5,10,0,8,0,2,9,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step356930 : Forces 13 101 14 [1,5,10,13,8,0,2,9,12,0,4,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step356931 : Forces 13 101 14 [1,5,10,0,8,13,2,9,12,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step407878 : Forces 13 101 15 [1,5,10,0,8,0,2,9,12,13,4,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step407879 : Forces 13 101 15 [1,5,10,14,8,0,2,9,12,13,4,3] [] Required := by
  refine collision 2 5 8 12 32 ?_
  decide +kernel

theorem step407880 : Forces 13 101 15 [1,5,10,0,8,14,2,9,12,13,4,3] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step356932 : Forces 13 101 14 [1,5,10,0,8,0,2,9,12,13,4,3] [] Required := by
  refine splitGap ?_ step407878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407879⟩, True.intro⟩, step407880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267309 : Forces 13 101 13 [1,5,10,0,8,0,2,9,12,0,4,3] [] Required := by
  refine splitGap ?_ step356929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356930⟩, True.intro⟩, step356931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267310 : Forces 13 101 13 [1,5,10,0,8,0,2,9,0,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step179435 : Forces 13 101 12 [1,5,10,0,8,0,2,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step267306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267307⟩, True.intro⟩, step267308⟩, True.intro⟩, True.intro⟩, step267309⟩, step267310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111831 : Forces 13 101 11 [1,5,10,0,8,0,2,9,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step179435
  decide +kernel

theorem step267311 : Forces 13 101 13 [1,5,0,10,8,0,2,9,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step267312 : Forces 13 101 13 [1,5,12,10,8,0,2,9,0,0,4,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step356933 : Forces 13 101 14 [1,5,0,10,8,12,2,9,0,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step356934 : Forces 13 101 14 [1,5,13,10,8,12,2,9,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step356935 : Forces 13 101 14 [1,5,0,10,8,12,2,9,13,0,4,3] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step356936 : Forces 13 101 14 [1,5,0,10,8,12,2,9,0,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step267313 : Forces 13 101 13 [1,5,0,10,8,12,2,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step356933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356935⟩, step356936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356937 : Forces 13 101 14 [1,5,0,10,8,0,2,9,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step356938 : Forces 13 101 14 [1,5,13,10,8,0,2,9,12,0,4,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step356939 : Forces 13 101 14 [1,5,0,10,8,13,2,9,12,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step356940 : Forces 13 101 14 [1,5,0,10,8,0,2,9,12,13,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step267314 : Forces 13 101 13 [1,5,0,10,8,0,2,9,12,0,4,3] [] Required := by
  refine splitGap ?_ step356937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356938⟩, True.intro⟩, True.intro⟩, step356939⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356941 : Forces 13 101 14 [1,5,0,10,8,0,2,9,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356942 : Forces 13 101 14 [1,5,13,10,8,0,2,9,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step407881 : Forces 13 101 15 [1,5,0,10,8,13,2,9,0,12,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step407882 : Forces 13 101 15 [1,5,14,10,8,13,2,9,0,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step407883 : Forces 13 101 15 [1,5,0,10,8,13,2,9,14,12,4,3] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step356943 : Forces 13 101 14 [1,5,0,10,8,13,2,9,0,12,4,3] [] Required := by
  refine splitGap ?_ step407881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356944 : Forces 13 101 14 [1,5,0,10,8,0,2,9,13,12,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step267315 : Forces 13 101 13 [1,5,0,10,8,0,2,9,0,12,4,3] [] Required := by
  refine splitGap ?_ step356941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356942⟩, True.intro⟩, True.intro⟩, step356943⟩, True.intro⟩, True.intro⟩, step356944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179436 : Forces 13 101 12 [1,5,0,10,8,0,2,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step267311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267312⟩, True.intro⟩, True.intro⟩, step267313⟩, True.intro⟩, True.intro⟩, step267314⟩, step267315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111832 : Forces 13 101 11 [1,5,0,10,8,0,2,9,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step179436
  decide +kernel

theorem step111833 : Forces 13 101 11 [1,5,0,0,8,10,2,9,0,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x32992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step267316 : Forces 13 101 13 [1,5,0,0,8,0,2,9,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step356945 : Forces 13 101 14 [1,5,12,0,8,0,2,9,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step356946 : Forces 13 101 14 [1,5,12,13,8,0,2,9,10,0,4,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step356947 : Forces 13 101 14 [1,5,12,0,8,13,2,9,10,0,4,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step356948 : Forces 13 101 14 [1,5,12,0,8,0,2,9,10,13,4,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step267317 : Forces 13 101 13 [1,5,12,0,8,0,2,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step356945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356946⟩, True.intro⟩, step356947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356949 : Forces 13 101 14 [1,5,0,12,8,0,2,9,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step356950 : Forces 13 101 14 [1,5,13,12,8,0,2,9,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step356951 : Forces 13 101 14 [1,5,0,12,8,13,2,9,10,0,4,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step356952 : Forces 13 101 14 [1,5,0,12,8,0,2,9,10,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step267318 : Forces 13 101 13 [1,5,0,12,8,0,2,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step356949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356950⟩, True.intro⟩, True.intro⟩, step356951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356953 : Forces 13 101 14 [1,5,0,0,8,12,2,9,10,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step356954 : Forces 13 101 14 [1,5,13,0,8,12,2,9,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step356955 : Forces 13 101 14 [1,5,0,13,8,12,2,9,10,0,4,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step356956 : Forces 13 101 14 [1,5,0,0,8,12,2,9,10,13,4,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step267319 : Forces 13 101 13 [1,5,0,0,8,12,2,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step356953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356954⟩, step356955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267320 : Forces 13 101 13 [1,5,0,0,8,0,2,9,10,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step179437 : Forces 13 101 12 [1,5,0,0,8,0,2,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step267316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267317⟩, step267318⟩, True.intro⟩, step267319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111834 : Forces 13 101 11 [1,5,0,0,8,0,2,9,10,0,4,3] [] Required := by
  refine advance 6 8 ?_ step179437
  decide +kernel

theorem step267321 : Forces 13 101 13 [1,5,0,0,8,0,2,9,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step267322 : Forces 13 101 13 [1,5,12,0,8,0,2,9,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step356957 : Forces 13 101 14 [1,5,0,12,8,0,2,9,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step433766 : Forces 13 101 16 [1,5,13,12,8,0,2,9,0,10,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step433767 : Forces 13 101 16 [1,5,13,12,8,15,2,9,0,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step433768 : Forces 13 101 16 [1,5,13,12,8,0,2,9,15,10,4,3] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step407884 : Forces 13 101 15 [1,5,13,12,8,0,2,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step433766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433767⟩, True.intro⟩, True.intro⟩, step433768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356958 : Forces 13 101 14 [1,5,13,12,8,0,2,9,0,10,4,3] [] Required := by
  refine advance 9 11 ?_ step407884
  decide +kernel

theorem step356959 : Forces 13 101 14 [1,5,0,12,8,13,2,9,0,10,4,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step356960 : Forces 13 101 14 [1,5,0,12,8,0,2,9,13,10,4,3] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step267323 : Forces 13 101 13 [1,5,0,12,8,0,2,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step356957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356958⟩, True.intro⟩, True.intro⟩, step356959⟩, True.intro⟩, True.intro⟩, step356960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267324 : Forces 13 101 13 [1,5,0,0,8,12,2,9,0,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step267325 : Forces 13 101 13 [1,5,0,0,8,0,2,9,12,10,4,3] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step179438 : Forces 13 101 12 [1,5,0,0,8,0,2,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step267321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267322⟩, step267323⟩, True.intro⟩, step267324⟩, True.intro⟩, True.intro⟩, step267325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111835 : Forces 13 101 11 [1,5,0,0,8,0,2,9,0,10,4,3] [] Required := by
  refine advance 6 8 ?_ step179438
  decide +kernel

theorem step59419 : Forces 13 101 10 [1,5,0,0,8,0,2,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step111830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111831⟩, step111832⟩, True.intro⟩, step111833⟩, True.intro⟩, True.intro⟩, step111834⟩, step111835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111836 : Forces 13 101 11 [1,5,0,0,8,0,2,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179439 : Forces 13 101 12 [1,5,10,0,8,0,2,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step267326 : Forces 13 101 13 [1,5,10,11,8,0,2,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267327 : Forces 13 101 13 [1,5,10,11,8,12,2,0,9,0,4,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step267328 : Forces 13 101 13 [1,5,10,11,8,0,2,12,9,0,4,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step267329 : Forces 13 101 13 [1,5,10,11,8,0,2,0,9,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step179440 : Forces 13 101 12 [1,5,10,11,8,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step267326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267327⟩, True.intro⟩, step267328⟩, True.intro⟩, step267329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267330 : Forces 13 101 13 [1,5,10,0,8,11,2,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step267331 : Forces 13 101 13 [1,5,10,12,8,11,2,0,9,0,4,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step267332 : Forces 13 101 13 [1,5,10,0,8,11,2,12,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step267333 : Forces 13 101 13 [1,5,10,0,8,11,2,0,9,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step179441 : Forces 13 101 12 [1,5,10,0,8,11,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step267330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267332⟩, True.intro⟩, step267333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267334 : Forces 13 101 13 [1,5,10,0,8,0,2,11,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step267335 : Forces 13 101 13 [1,5,10,12,8,0,2,11,9,0,4,3] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step267336 : Forces 13 101 13 [1,5,10,0,8,12,2,11,9,0,4,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step267337 : Forces 13 101 13 [1,5,10,0,8,0,2,11,9,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step179442 : Forces 13 101 12 [1,5,10,0,8,0,2,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step267334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267335⟩, True.intro⟩, step267336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179443 : Forces 13 101 12 [1,5,10,0,8,0,2,0,9,11,4,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step111837 : Forces 13 101 11 [1,5,10,0,8,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step179439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179440⟩, True.intro⟩, step179441⟩, True.intro⟩, step179442⟩, True.intro⟩, step179443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179444 : Forces 13 101 12 [1,5,0,10,8,0,2,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267338 : Forces 13 101 13 [1,5,11,10,8,0,2,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step267339 : Forces 13 101 13 [1,5,11,10,8,12,2,0,9,0,4,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step267340 : Forces 13 101 13 [1,5,11,10,8,0,2,12,9,0,4,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step267341 : Forces 13 101 13 [1,5,11,10,8,0,2,0,9,12,4,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step179445 : Forces 13 101 12 [1,5,11,10,8,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step267338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267339⟩, True.intro⟩, step267340⟩, True.intro⟩, step267341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267342 : Forces 13 101 13 [1,5,0,10,8,11,2,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step267343 : Forces 13 101 13 [1,5,12,10,8,11,2,0,9,0,4,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step267344 : Forces 13 101 13 [1,5,0,10,8,11,2,12,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step267345 : Forces 13 101 13 [1,5,0,10,8,11,2,0,9,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step179446 : Forces 13 101 12 [1,5,0,10,8,11,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step267342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267344⟩, True.intro⟩, step267345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267346 : Forces 13 101 13 [1,5,0,10,8,0,2,11,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step267347 : Forces 13 101 13 [1,5,12,10,8,0,2,11,9,0,4,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step267348 : Forces 13 101 13 [1,5,0,10,8,12,2,11,9,0,4,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step267349 : Forces 13 101 13 [1,5,0,10,8,0,2,11,9,12,4,3] [] Required := by
  refine priced 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step179447 : Forces 13 101 12 [1,5,0,10,8,0,2,11,9,0,4,3] [] Required := by
  refine splitGap ?_ step267346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267347⟩, True.intro⟩, True.intro⟩, step267348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179448 : Forces 13 101 12 [1,5,0,10,8,0,2,0,9,11,4,3] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step111838 : Forces 13 101 11 [1,5,0,10,8,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step179444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179445⟩, True.intro⟩, True.intro⟩, step179446⟩, True.intro⟩, step179447⟩, True.intro⟩, step179448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179449 : Forces 13 101 12 [1,5,0,0,8,10,2,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step356961 : Forces 13 101 14 [1,5,11,0,8,10,2,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step407885 : Forces 13 101 15 [1,5,11,13,8,10,2,0,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step407886 : Forces 13 101 15 [1,5,11,13,8,10,2,14,9,0,4,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step407887 : Forces 13 101 15 [1,5,11,13,8,10,2,0,9,14,4,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step356962 : Forces 13 101 14 [1,5,11,13,8,10,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step407885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407886⟩, True.intro⟩, step407887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407888 : Forces 13 101 15 [1,5,11,0,8,10,2,13,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step407889 : Forces 13 101 15 [1,5,11,14,8,10,2,13,9,0,4,3] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step407890 : Forces 13 101 15 [1,5,11,0,8,10,2,13,9,14,4,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step356963 : Forces 13 101 14 [1,5,11,0,8,10,2,13,9,0,4,3] [] Required := by
  refine splitGap ?_ step407888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356964 : Forces 13 101 14 [1,5,11,0,8,10,2,0,9,13,4,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step267350 : Forces 13 101 13 [1,5,11,0,8,10,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step356961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356963⟩, True.intro⟩, step356964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179450 : Forces 13 101 12 [1,5,11,0,8,10,2,0,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267350
  decide +kernel

theorem step356965 : Forces 13 101 14 [1,5,0,11,8,10,2,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356966 : Forces 13 101 14 [1,5,13,11,8,10,2,0,9,0,4,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step407891 : Forces 13 101 15 [1,5,0,11,8,10,2,13,9,0,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407892 : Forces 13 101 15 [1,5,14,11,8,10,2,13,9,0,4,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step407893 : Forces 13 101 15 [1,5,0,11,8,10,2,13,9,14,4,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step356967 : Forces 13 101 14 [1,5,0,11,8,10,2,13,9,0,4,3] [] Required := by
  refine splitGap ?_ step407891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356968 : Forces 13 101 14 [1,5,0,11,8,10,2,0,9,13,4,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step267351 : Forces 13 101 13 [1,5,0,11,8,10,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step356965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356967⟩, True.intro⟩, step356968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179451 : Forces 13 101 12 [1,5,0,11,8,10,2,0,9,0,4,3] [] Required := by
  refine advance 5 7 ?_ step267351
  decide +kernel

theorem step179452 : Forces 13 101 12 [1,5,0,0,8,10,2,11,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step179453 : Forces 13 101 12 [1,5,0,0,8,10,2,0,9,11,4,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step111839 : Forces 13 101 11 [1,5,0,0,8,10,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step179449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179450⟩, step179451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179452⟩, True.intro⟩, step179453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179454 : Forces 13 101 12 [1,5,0,0,8,0,2,10,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step356969 : Forces 13 101 14 [1,5,11,0,8,0,2,10,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step356970 : Forces 13 101 14 [1,5,11,13,8,0,2,10,9,0,4,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step356971 : Forces 13 101 14 [1,5,11,0,8,13,2,10,9,0,4,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step356972 : Forces 13 101 14 [1,5,11,0,8,0,2,10,9,13,4,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step267352 : Forces 13 101 13 [1,5,11,0,8,0,2,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step356969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356970⟩, True.intro⟩, step356971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179455 : Forces 13 101 12 [1,5,11,0,8,0,2,10,9,0,4,3] [] Required := by
  refine advance 6 8 ?_ step267352
  decide +kernel

theorem step179456 : Forces 13 101 12 [1,5,0,11,8,0,2,10,9,0,4,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step179457 : Forces 13 101 12 [1,5,0,0,8,11,2,10,9,0,4,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step179458 : Forces 13 101 12 [1,5,0,0,8,0,2,10,9,11,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111840 : Forces 13 101 11 [1,5,0,0,8,0,2,10,9,0,4,3] [] Required := by
  refine splitGap ?_ step179454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179455⟩, step179456⟩, True.intro⟩, step179457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179459 : Forces 13 101 12 [1,5,0,0,8,0,2,0,9,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179460 : Forces 13 101 12 [1,5,11,0,8,0,2,0,9,10,4,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step179461 : Forces 13 101 12 [1,5,0,11,8,0,2,0,9,10,4,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step179462 : Forces 13 101 12 [1,5,0,0,8,11,2,0,9,10,4,3] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step179463 : Forces 13 101 12 [1,5,0,0,8,0,2,11,9,10,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111841 : Forces 13 101 11 [1,5,0,0,8,0,2,0,9,10,4,3] [] Required := by
  refine splitGap ?_ step179459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179460⟩, step179461⟩, True.intro⟩, step179462⟩, True.intro⟩, step179463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59420 : Forces 13 101 10 [1,5,0,0,8,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step111836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111837⟩, step111838⟩, True.intro⟩, step111839⟩, True.intro⟩, step111840⟩, True.intro⟩, step111841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111842 : Forces 13 101 11 [1,5,0,0,8,0,2,0,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111843 : Forces 13 101 11 [1,5,10,0,8,0,2,0,0,9,4,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step179464 : Forces 13 101 12 [1,5,0,10,8,0,2,0,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179465 : Forces 13 101 12 [1,5,11,10,8,0,2,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step179466 : Forces 13 101 12 [1,5,0,10,8,11,2,0,0,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step179467 : Forces 13 101 12 [1,5,0,10,8,0,2,11,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step267353 : Forces 13 101 13 [1,5,0,10,8,0,2,0,11,9,4,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267354 : Forces 13 101 13 [1,5,12,10,8,0,2,0,11,9,4,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step267355 : Forces 13 101 13 [1,5,0,10,8,12,2,0,11,9,4,3] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step267356 : Forces 13 101 13 [1,5,0,10,8,0,2,12,11,9,4,3] [] Required := by
  refine priced 10000 [(430,p 0x4c831441882c518828c2),(645,p 0x44831439882c518828c2),(108,p 0x22398a1c318818c2)] ?_
  decide +kernel

theorem step179468 : Forces 13 101 12 [1,5,0,10,8,0,2,0,11,9,4,3] [] Required := by
  refine splitGap ?_ step267353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267354⟩, True.intro⟩, True.intro⟩, step267355⟩, True.intro⟩, step267356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111844 : Forces 13 101 11 [1,5,0,10,8,0,2,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step179464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179465⟩, True.intro⟩, True.intro⟩, step179466⟩, True.intro⟩, step179467⟩, step179468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111845 : Forces 13 101 11 [1,5,0,0,8,10,2,0,0,9,4,3] [] Required := by
  refine priced 4 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6)] ?_
  decide +kernel

theorem step179469 : Forces 13 101 12 [1,5,0,0,8,0,2,10,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step179470 : Forces 13 101 12 [1,5,11,0,8,0,2,10,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step407894 : Forces 13 101 15 [1,5,0,11,8,0,2,10,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407895 : Forces 13 101 15 [1,5,14,11,8,0,2,10,0,9,4,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step407896 : Forces 13 101 15 [1,5,0,11,8,14,2,10,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step407897 : Forces 13 101 15 [1,5,0,11,8,0,2,10,14,9,4,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step356973 : Forces 13 101 14 [1,5,0,11,8,0,2,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step407894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407895⟩, True.intro⟩, True.intro⟩, step407896⟩, True.intro⟩, True.intro⟩, step407897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267357 : Forces 13 101 13 [1,5,0,11,8,0,2,10,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step356973
  decide +kernel

theorem step179471 : Forces 13 101 12 [1,5,0,11,8,0,2,10,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step267357
  decide +kernel

theorem step179472 : Forces 13 101 12 [1,5,0,0,8,11,2,10,0,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step179473 : Forces 13 101 12 [1,5,0,0,8,0,2,10,11,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111846 : Forces 13 101 11 [1,5,0,0,8,0,2,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step179469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179470⟩, step179471⟩, True.intro⟩, step179472⟩, True.intro⟩, True.intro⟩, step179473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179474 : Forces 13 101 12 [1,5,0,0,8,0,2,0,10,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179475 : Forces 13 101 12 [1,5,11,0,8,0,2,0,10,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step179476 : Forces 13 101 12 [1,5,0,11,8,0,2,0,10,9,4,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step179477 : Forces 13 101 12 [1,5,0,0,8,11,2,0,10,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step179478 : Forces 13 101 12 [1,5,0,0,8,0,2,11,10,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step111847 : Forces 13 101 11 [1,5,0,0,8,0,2,0,10,9,4,3] [] Required := by
  refine splitGap ?_ step179474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179475⟩, step179476⟩, True.intro⟩, step179477⟩, True.intro⟩, step179478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59421 : Forces 13 101 10 [1,5,0,0,8,0,2,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step111842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111843⟩, step111844⟩, True.intro⟩, step111845⟩, True.intro⟩, step111846⟩, step111847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
