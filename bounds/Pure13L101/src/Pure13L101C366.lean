import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step58683 : Forces 13 101 10 [1,5,0,0,0,0,2,8,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step58684 : Forces 13 101 10 [1,5,9,0,0,0,2,8,0,0,3,4] [] Required := by
  refine priced 2 [(1,p 0x5494a47962108),(1,p 0x152529162108)] ?_
  decide +kernel

theorem step178356 : Forces 13 101 12 [1,5,0,9,0,0,2,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step266308 : Forces 13 101 13 [1,5,11,9,0,0,2,8,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step356078 : Forces 13 101 14 [1,5,11,9,12,0,2,8,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step356079 : Forces 13 101 14 [1,5,11,9,12,13,2,8,0,0,3,4] [] Required := by
  refine collision 1 4 4 6 25 ?_
  decide +kernel

theorem step356080 : Forces 13 101 14 [1,5,11,9,12,0,2,8,13,0,3,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step356081 : Forces 13 101 14 [1,5,11,9,12,0,2,8,0,13,3,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step266309 : Forces 13 101 13 [1,5,11,9,12,0,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step356078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356079⟩, True.intro⟩, True.intro⟩, step356080⟩, step356081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266310 : Forces 13 101 13 [1,5,11,9,0,12,2,8,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xcaa4a5025271e2948),(1,p 0xca64a5025271e2948),(1,p 0xca64a502527162948)] ?_
  decide +kernel

theorem step266311 : Forces 13 101 13 [1,5,11,9,0,0,2,8,12,0,3,4] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step266312 : Forces 13 101 13 [1,5,11,9,0,0,2,8,0,12,3,4] [] Required := by
  refine priced 2 [(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step178357 : Forces 13 101 12 [1,5,11,9,0,0,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step266308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266309⟩, step266310⟩, True.intro⟩, True.intro⟩, step266311⟩, step266312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266313 : Forces 13 101 13 [1,5,0,9,11,0,2,8,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356082 : Forces 13 101 14 [1,5,12,9,11,0,2,8,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step356083 : Forces 13 101 14 [1,5,12,9,11,13,2,8,0,0,3,4] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step356084 : Forces 13 101 14 [1,5,12,9,11,0,2,8,13,0,3,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step356085 : Forces 13 101 14 [1,5,12,9,11,0,2,8,0,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step266314 : Forces 13 101 13 [1,5,12,9,11,0,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step356082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356083⟩, True.intro⟩, True.intro⟩, step356084⟩, step356085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356086 : Forces 13 101 14 [1,5,0,9,11,12,2,8,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step356087 : Forces 13 101 14 [1,5,13,9,11,12,2,8,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step356088 : Forces 13 101 14 [1,5,0,9,11,12,2,8,13,0,3,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step356089 : Forces 13 101 14 [1,5,0,9,11,12,2,8,0,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step266315 : Forces 13 101 13 [1,5,0,9,11,12,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step356086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356088⟩, step356089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266316 : Forces 13 101 13 [1,5,0,9,11,0,2,8,12,0,3,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step356090 : Forces 13 101 14 [1,5,0,9,11,0,2,8,0,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356091 : Forces 13 101 14 [1,5,13,9,11,0,2,8,0,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step356092 : Forces 13 101 14 [1,5,0,9,11,13,2,8,0,12,3,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step356093 : Forces 13 101 14 [1,5,0,9,11,0,2,8,13,12,3,4] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step266317 : Forces 13 101 13 [1,5,0,9,11,0,2,8,0,12,3,4] [] Required := by
  refine splitGap ?_ step356090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356091⟩, True.intro⟩, True.intro⟩, step356092⟩, True.intro⟩, True.intro⟩, step356093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178358 : Forces 13 101 12 [1,5,0,9,11,0,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step266313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266314⟩, True.intro⟩, True.intro⟩, step266315⟩, True.intro⟩, True.intro⟩, step266316⟩, step266317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266318 : Forces 13 101 13 [1,5,0,9,0,11,2,8,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step266319 : Forces 13 101 13 [1,5,12,9,0,11,2,8,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step266320 : Forces 13 101 13 [1,5,0,9,12,11,2,8,0,0,3,4] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step407422 : Forces 13 101 15 [1,5,0,9,0,11,2,8,12,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407423 : Forces 13 101 15 [1,5,14,9,0,11,2,8,12,0,3,4] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step433611 : Forces 13 101 16 [1,5,0,9,14,11,2,8,12,0,3,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433612 : Forces 13 101 16 [1,5,15,9,14,11,2,8,12,0,3,4] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step433613 : Forces 13 101 16 [1,5,0,9,14,11,2,8,12,15,3,4] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step407424 : Forces 13 101 15 [1,5,0,9,14,11,2,8,12,0,3,4] [] Required := by
  refine splitGap ?_ step433611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407425 : Forces 13 101 15 [1,5,0,9,0,11,2,8,12,14,3,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step356094 : Forces 13 101 14 [1,5,0,9,0,11,2,8,12,0,3,4] [] Required := by
  refine splitGap ?_ step407422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407423⟩, True.intro⟩, step407424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266321 : Forces 13 101 13 [1,5,0,9,0,11,2,8,12,0,3,4] [] Required := by
  refine advance 5 7 ?_ step356094
  decide +kernel

theorem step266322 : Forces 13 101 13 [1,5,0,9,0,11,2,8,0,12,3,4] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step178359 : Forces 13 101 12 [1,5,0,9,0,11,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step266318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266319⟩, True.intro⟩, step266320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266321⟩, step266322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266323 : Forces 13 101 13 [1,5,0,9,0,0,2,8,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step266324 : Forces 13 101 13 [1,5,12,9,0,0,2,8,11,0,3,4] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step266325 : Forces 13 101 13 [1,5,0,9,12,0,2,8,11,0,3,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step356095 : Forces 13 101 14 [1,5,0,9,0,12,2,8,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step356096 : Forces 13 101 14 [1,5,13,9,0,12,2,8,11,0,3,4] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step356097 : Forces 13 101 14 [1,5,0,9,13,12,2,8,11,0,3,4] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step356098 : Forces 13 101 14 [1,5,0,9,0,12,2,8,11,13,3,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step266326 : Forces 13 101 13 [1,5,0,9,0,12,2,8,11,0,3,4] [] Required := by
  refine splitGap ?_ step356095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356096⟩, True.intro⟩, step356097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266327 : Forces 13 101 13 [1,5,0,9,0,0,2,8,11,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step178360 : Forces 13 101 12 [1,5,0,9,0,0,2,8,11,0,3,4] [] Required := by
  refine splitGap ?_ step266323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266324⟩, True.intro⟩, step266325⟩, step266326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266328 : Forces 13 101 13 [1,5,0,9,0,0,2,8,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step266329 : Forces 13 101 13 [1,5,12,9,0,0,2,8,0,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step356099 : Forces 13 101 14 [1,5,0,9,12,0,2,8,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356100 : Forces 13 101 14 [1,5,13,9,12,0,2,8,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step356101 : Forces 13 101 14 [1,5,0,9,12,13,2,8,0,11,3,4] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step356102 : Forces 13 101 14 [1,5,0,9,12,0,2,8,13,11,3,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step266330 : Forces 13 101 13 [1,5,0,9,12,0,2,8,0,11,3,4] [] Required := by
  refine splitGap ?_ step356099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356100⟩, True.intro⟩, True.intro⟩, step356101⟩, True.intro⟩, True.intro⟩, step356102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266331 : Forces 13 101 13 [1,5,0,9,0,12,2,8,0,11,3,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step266332 : Forces 13 101 13 [1,5,0,9,0,0,2,8,12,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step178361 : Forces 13 101 12 [1,5,0,9,0,0,2,8,0,11,3,4] [] Required := by
  refine splitGap ?_ step266328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266329⟩, True.intro⟩, step266330⟩, step266331⟩, True.intro⟩, True.intro⟩, step266332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111089 : Forces 13 101 11 [1,5,0,9,0,0,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step178356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178357⟩, True.intro⟩, step178358⟩, step178359⟩, True.intro⟩, True.intro⟩, step178360⟩, step178361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58685 : Forces 13 101 10 [1,5,0,9,0,0,2,8,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step111089
  decide +kernel

theorem step178362 : Forces 13 101 12 [1,5,0,0,9,0,2,8,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266333 : Forces 13 101 13 [1,5,11,0,9,0,2,8,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step356103 : Forces 13 101 14 [1,5,11,12,9,0,2,8,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step356104 : Forces 13 101 14 [1,5,11,12,9,13,2,8,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step356105 : Forces 13 101 14 [1,5,11,12,9,0,2,8,13,0,3,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step356106 : Forces 13 101 14 [1,5,11,12,9,0,2,8,0,13,3,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step266334 : Forces 13 101 13 [1,5,11,12,9,0,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step356103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356104⟩, True.intro⟩, True.intro⟩, step356105⟩, step356106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266335 : Forces 13 101 13 [1,5,11,0,9,12,2,8,0,0,3,4] [] Required := by
  refine priced 5 [(1,p 0xca64a502527162106),(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step356107 : Forces 13 101 14 [1,5,11,0,9,0,2,8,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step356108 : Forces 13 101 14 [1,5,11,13,9,0,2,8,12,0,3,4] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step356109 : Forces 13 101 14 [1,5,11,0,9,13,2,8,12,0,3,4] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step356110 : Forces 13 101 14 [1,5,11,0,9,0,2,8,12,13,3,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step266336 : Forces 13 101 13 [1,5,11,0,9,0,2,8,12,0,3,4] [] Required := by
  refine splitGap ?_ step356107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356108⟩, True.intro⟩, step356109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266337 : Forces 13 101 13 [1,5,11,0,9,0,2,8,0,12,3,4] [] Required := by
  refine priced 9998 [(588,p 0x64c4a0624e4c831478a41852082902),(2353,p 0x1294873182108)] ?_
  decide +kernel

theorem step178363 : Forces 13 101 12 [1,5,11,0,9,0,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step266333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266334⟩, True.intro⟩, step266335⟩, True.intro⟩, True.intro⟩, step266336⟩, step266337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266338 : Forces 13 101 13 [1,5,0,11,9,0,2,8,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356111 : Forces 13 101 14 [1,5,12,11,9,0,2,8,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step356112 : Forces 13 101 14 [1,5,12,11,9,13,2,8,0,0,3,4] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step356113 : Forces 13 101 14 [1,5,12,11,9,0,2,8,13,0,3,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step356114 : Forces 13 101 14 [1,5,12,11,9,0,2,8,0,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step266339 : Forces 13 101 13 [1,5,12,11,9,0,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step356111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356112⟩, True.intro⟩, True.intro⟩, step356113⟩, step356114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356115 : Forces 13 101 14 [1,5,0,11,9,12,2,8,0,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step356116 : Forces 13 101 14 [1,5,13,11,9,12,2,8,0,0,3,4] [] Required := by
  refine priced 3 [(1,p 0x194c94a04a4e)] ?_
  decide +kernel

theorem step356117 : Forces 13 101 14 [1,5,0,11,9,12,2,8,13,0,3,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step356118 : Forces 13 101 14 [1,5,0,11,9,12,2,8,0,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step266340 : Forces 13 101 13 [1,5,0,11,9,12,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step356115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356117⟩, step356118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266341 : Forces 13 101 13 [1,5,0,11,9,0,2,8,12,0,3,4] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step356119 : Forces 13 101 14 [1,5,0,11,9,0,2,8,0,12,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356120 : Forces 13 101 14 [1,5,13,11,9,0,2,8,0,12,3,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step356121 : Forces 13 101 14 [1,5,0,11,9,13,2,8,0,12,3,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step356122 : Forces 13 101 14 [1,5,0,11,9,0,2,8,13,12,3,4] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step266342 : Forces 13 101 13 [1,5,0,11,9,0,2,8,0,12,3,4] [] Required := by
  refine splitGap ?_ step356119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356120⟩, True.intro⟩, True.intro⟩, step356121⟩, True.intro⟩, True.intro⟩, step356122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178364 : Forces 13 101 12 [1,5,0,11,9,0,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step266338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266339⟩, True.intro⟩, True.intro⟩, step266340⟩, True.intro⟩, True.intro⟩, step266341⟩, step266342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178365 : Forces 13 101 12 [1,5,0,0,9,11,2,8,0,0,3,4] [] Required := by
  refine priced 3 [(1,p 0x653252812938b1c318818c2)] ?_
  decide +kernel

theorem step266343 : Forces 13 101 13 [1,5,0,0,9,0,2,8,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step356123 : Forces 13 101 14 [1,5,12,0,9,0,2,8,11,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step407426 : Forces 13 101 15 [1,5,12,13,9,0,2,8,11,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step407427 : Forces 13 101 15 [1,5,12,13,9,14,2,8,11,0,3,4] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step407428 : Forces 13 101 15 [1,5,12,13,9,0,2,8,11,14,3,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step356124 : Forces 13 101 14 [1,5,12,13,9,0,2,8,11,0,3,4] [] Required := by
  refine splitGap ?_ step407426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356125 : Forces 13 101 14 [1,5,12,0,9,13,2,8,11,0,3,4] [] Required := by
  refine priced 3 [(1,p 0x314a162106)] ?_
  decide +kernel

theorem step356126 : Forces 13 101 14 [1,5,12,0,9,0,2,8,11,13,3,4] [] Required := by
  refine priced 9996 [(76,p 0x54a31499041882084102),(687,p 0x4c931478a41852082902),(153,p 0x4c831478a41852082902)] ?_
  decide +kernel

theorem step266344 : Forces 13 101 13 [1,5,12,0,9,0,2,8,11,0,3,4] [] Required := by
  refine splitGap ?_ step356123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356124⟩, True.intro⟩, step356125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266345 : Forces 13 101 13 [1,5,0,12,9,0,2,8,11,0,3,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step266346 : Forces 13 101 13 [1,5,0,0,9,12,2,8,11,0,3,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step266347 : Forces 13 101 13 [1,5,0,0,9,0,2,8,11,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step178366 : Forces 13 101 12 [1,5,0,0,9,0,2,8,11,0,3,4] [] Required := by
  refine splitGap ?_ step266343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266344⟩, step266345⟩, True.intro⟩, step266346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266348 : Forces 13 101 13 [1,5,0,0,9,0,2,8,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266349 : Forces 13 101 13 [1,5,12,0,9,0,2,8,0,11,3,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step356127 : Forces 13 101 14 [1,5,0,12,9,0,2,8,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356128 : Forces 13 101 14 [1,5,13,12,9,0,2,8,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step356129 : Forces 13 101 14 [1,5,0,12,9,13,2,8,0,11,3,4] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step356130 : Forces 13 101 14 [1,5,0,12,9,0,2,8,13,11,3,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step266350 : Forces 13 101 13 [1,5,0,12,9,0,2,8,0,11,3,4] [] Required := by
  refine splitGap ?_ step356127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356128⟩, True.intro⟩, True.intro⟩, step356129⟩, True.intro⟩, True.intro⟩, step356130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266351 : Forces 13 101 13 [1,5,0,0,9,12,2,8,0,11,3,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step266352 : Forces 13 101 13 [1,5,0,0,9,0,2,8,12,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step178367 : Forces 13 101 12 [1,5,0,0,9,0,2,8,0,11,3,4] [] Required := by
  refine splitGap ?_ step266348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266349⟩, step266350⟩, True.intro⟩, step266351⟩, True.intro⟩, True.intro⟩, step266352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111090 : Forces 13 101 11 [1,5,0,0,9,0,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step178362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178363⟩, step178364⟩, True.intro⟩, step178365⟩, True.intro⟩, True.intro⟩, step178366⟩, step178367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58686 : Forces 13 101 10 [1,5,0,0,9,0,2,8,0,0,3,4] [] Required := by
  refine advance 6 8 ?_ step111090
  decide +kernel

theorem step58687 : Forces 13 101 10 [1,5,0,0,0,9,2,8,0,0,3,4] [] Required := by
  refine priced 1 [(1,p 0x5494a459218c6)] ?_
  decide +kernel

theorem step58688 : Forces 13 101 10 [1,5,0,0,0,0,2,8,9,0,3,4] [] Required := by
  refine priced 9998 [(769,p 0x326292314818a3934cf2c518828c2),(769,p 0x14a50f2c91c318818c2),(770,p 0x1a59218c6),(769,p 0x2108)] ?_
  decide +kernel

theorem step58689 : Forces 13 101 10 [1,5,0,0,0,0,2,8,0,9,3,4] [] Required := by
  refine priced 9999 [(588,p 0x19312818939344f2c518828c2),(1177,p 0x12948f2c91c318818c2),(1176,p 0x25291e59218c6),(1765,p 0x162108)] ?_
  decide +kernel

theorem step27083 : Forces 13 101 9 [1,5,0,0,0,0,2,8,0,0,3,4] [] Required := by
  refine splitGap ?_ step58683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58684⟩, step58685⟩, step58686⟩, step58687⟩, True.intro⟩, True.intro⟩, step58688⟩, step58689⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
