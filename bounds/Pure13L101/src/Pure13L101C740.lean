import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step66377 : Forces 13 101 10 [1,6,0,0,0,0,8,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step121640 : Forces 13 101 11 [1,6,9,0,0,0,8,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a278a41852082902),(1,p 0x32c92940949c89e68841842082102),(1,p 0x194c94a079a2908)] ?_
  decide +kernel

theorem step194129 : Forces 13 101 12 [1,6,9,10,0,0,8,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step365403 : Forces 13 101 14 [1,6,9,10,11,0,8,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365404 : Forces 13 101 14 [1,6,9,10,11,13,8,4,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step365405 : Forces 13 101 14 [1,6,9,10,11,0,8,4,13,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step365406 : Forces 13 101 14 [1,6,9,10,11,0,8,4,0,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step282933 : Forces 13 101 13 [1,6,9,10,11,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365404⟩, True.intro⟩, True.intro⟩, step365405⟩, step365406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194130 : Forces 13 101 12 [1,6,9,10,11,0,8,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282933
  decide +kernel

theorem step194131 : Forces 13 101 12 [1,6,9,10,0,11,8,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step194132 : Forces 13 101 12 [1,6,9,10,0,0,8,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step194133 : Forces 13 101 12 [1,6,9,10,0,0,8,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121641 : Forces 13 101 11 [1,6,9,10,0,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194130⟩, step194131⟩, True.intro⟩, True.intro⟩, step194132⟩, step194133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194134 : Forces 13 101 12 [1,6,9,0,10,0,8,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step365407 : Forces 13 101 14 [1,6,9,11,10,0,8,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365408 : Forces 13 101 14 [1,6,9,11,10,13,8,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step412352 : Forces 13 101 15 [1,6,9,11,10,0,8,4,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412353 : Forces 13 101 15 [1,6,9,11,10,14,8,4,13,0,2,3] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step412354 : Forces 13 101 15 [1,6,9,11,10,0,8,4,13,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step365409 : Forces 13 101 14 [1,6,9,11,10,0,8,4,13,0,2,3] [] Required := by
  refine splitGap ?_ step412352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365410 : Forces 13 101 14 [1,6,9,11,10,0,8,4,0,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step282934 : Forces 13 101 13 [1,6,9,11,10,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365408⟩, True.intro⟩, True.intro⟩, step365409⟩, step365410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194135 : Forces 13 101 12 [1,6,9,11,10,0,8,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282934
  decide +kernel

theorem step365411 : Forces 13 101 14 [1,6,9,0,10,11,8,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step365412 : Forces 13 101 14 [1,6,9,13,10,11,8,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step412355 : Forces 13 101 15 [1,6,9,0,10,11,8,4,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412356 : Forces 13 101 15 [1,6,9,14,10,11,8,4,13,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step412357 : Forces 13 101 15 [1,6,9,0,10,11,8,4,13,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step365413 : Forces 13 101 14 [1,6,9,0,10,11,8,4,13,0,2,3] [] Required := by
  refine splitGap ?_ step412355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365414 : Forces 13 101 14 [1,6,9,0,10,11,8,4,0,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step282935 : Forces 13 101 13 [1,6,9,0,10,11,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365412⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365413⟩, step365414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194136 : Forces 13 101 12 [1,6,9,0,10,11,8,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282935
  decide +kernel

theorem step194137 : Forces 13 101 12 [1,6,9,0,10,0,8,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step194138 : Forces 13 101 12 [1,6,9,0,10,0,8,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121642 : Forces 13 101 11 [1,6,9,0,10,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194135⟩, True.intro⟩, step194136⟩, True.intro⟩, True.intro⟩, step194137⟩, step194138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194139 : Forces 13 101 12 [1,6,9,0,0,10,8,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262278a41852082902),(1,p 0xcb24a5025271e68841842082102),(1,p 0x65325281a2908)] ?_
  decide +kernel

theorem step194140 : Forces 13 101 12 [1,6,9,11,0,10,8,4,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step365415 : Forces 13 101 14 [1,6,9,0,11,10,8,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step365416 : Forces 13 101 14 [1,6,9,13,11,10,8,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step412358 : Forces 13 101 15 [1,6,9,0,11,10,8,4,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412359 : Forces 13 101 15 [1,6,9,14,11,10,8,4,13,0,2,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step412360 : Forces 13 101 15 [1,6,9,0,11,10,8,4,13,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step365417 : Forces 13 101 14 [1,6,9,0,11,10,8,4,13,0,2,3] [] Required := by
  refine splitGap ?_ step412358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412359⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365418 : Forces 13 101 14 [1,6,9,0,11,10,8,4,0,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step282936 : Forces 13 101 13 [1,6,9,0,11,10,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365417⟩, step365418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194141 : Forces 13 101 12 [1,6,9,0,11,10,8,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282936
  decide +kernel

theorem step194142 : Forces 13 101 12 [1,6,9,0,0,10,8,4,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step194143 : Forces 13 101 12 [1,6,9,0,0,10,8,4,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step121643 : Forces 13 101 11 [1,6,9,0,0,10,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194140⟩, step194141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194142⟩, step194143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121644 : Forces 13 101 11 [1,6,9,0,0,0,8,4,10,0,2,3] [] Required := by
  refine priced 1 [(1,p 0xa5286962108)] ?_
  decide +kernel

theorem step121645 : Forces 13 101 11 [1,6,9,0,0,0,8,4,0,10,2,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step66378 : Forces 13 101 10 [1,6,9,0,0,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121641⟩, step121642⟩, step121643⟩, True.intro⟩, True.intro⟩, step121644⟩, step121645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121646 : Forces 13 101 11 [1,6,0,9,0,0,8,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step194144 : Forces 13 101 12 [1,6,10,9,0,0,8,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step365419 : Forces 13 101 14 [1,6,10,9,11,0,8,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365420 : Forces 13 101 14 [1,6,10,9,11,13,8,4,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step365421 : Forces 13 101 14 [1,6,10,9,11,0,8,4,13,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step365422 : Forces 13 101 14 [1,6,10,9,11,0,8,4,0,13,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a0318c),(1,p 0x318c)] ?_
  decide +kernel

theorem step282937 : Forces 13 101 13 [1,6,10,9,11,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365420⟩, True.intro⟩, True.intro⟩, step365421⟩, step365422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194145 : Forces 13 101 12 [1,6,10,9,11,0,8,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282937
  decide +kernel

theorem step194146 : Forces 13 101 12 [1,6,10,9,0,11,8,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step365423 : Forces 13 101 14 [1,6,10,9,0,0,8,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step412361 : Forces 13 101 15 [1,6,10,9,13,0,8,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step412362 : Forces 13 101 15 [1,6,10,9,13,14,8,4,11,0,2,3] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step412363 : Forces 13 101 15 [1,6,10,9,13,0,8,4,11,14,2,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step365424 : Forces 13 101 14 [1,6,10,9,13,0,8,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365425 : Forces 13 101 14 [1,6,10,9,0,13,8,4,11,0,2,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step365426 : Forces 13 101 14 [1,6,10,9,0,0,8,4,11,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step282938 : Forces 13 101 13 [1,6,10,9,0,0,8,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365424⟩, step365425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194147 : Forces 13 101 12 [1,6,10,9,0,0,8,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282938
  decide +kernel

theorem step194148 : Forces 13 101 12 [1,6,10,9,0,0,8,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121647 : Forces 13 101 11 [1,6,10,9,0,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194145⟩, step194146⟩, True.intro⟩, True.intro⟩, step194147⟩, step194148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194149 : Forces 13 101 12 [1,6,0,9,10,0,8,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step365427 : Forces 13 101 14 [1,6,11,9,10,0,8,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step412364 : Forces 13 101 15 [1,6,11,9,10,13,8,4,0,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step412365 : Forces 13 101 15 [1,6,11,9,10,13,8,4,14,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step412366 : Forces 13 101 15 [1,6,11,9,10,13,8,4,0,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step365428 : Forces 13 101 14 [1,6,11,9,10,13,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step412364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412365⟩, step412366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365429 : Forces 13 101 14 [1,6,11,9,10,0,8,4,13,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step365430 : Forces 13 101 14 [1,6,11,9,10,0,8,4,0,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step282939 : Forces 13 101 13 [1,6,11,9,10,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365428⟩, True.intro⟩, True.intro⟩, step365429⟩, step365430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194150 : Forces 13 101 12 [1,6,11,9,10,0,8,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282939
  decide +kernel

theorem step194151 : Forces 13 101 12 [1,6,0,9,10,11,8,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step365431 : Forces 13 101 14 [1,6,0,9,10,0,8,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step365432 : Forces 13 101 14 [1,6,13,9,10,0,8,4,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step365433 : Forces 13 101 14 [1,6,0,9,10,13,8,4,11,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step365434 : Forces 13 101 14 [1,6,0,9,10,0,8,4,11,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step282940 : Forces 13 101 13 [1,6,0,9,10,0,8,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365432⟩, True.intro⟩, True.intro⟩, step365433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194152 : Forces 13 101 12 [1,6,0,9,10,0,8,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282940
  decide +kernel

theorem step412367 : Forces 13 101 15 [1,6,0,9,10,0,8,4,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435918 : Forces 13 101 16 [1,6,14,9,10,0,8,4,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435919 : Forces 13 101 16 [1,6,14,9,10,15,8,4,0,11,2,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step435920 : Forces 13 101 16 [1,6,14,9,10,0,8,4,15,11,2,3] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step412368 : Forces 13 101 15 [1,6,14,9,10,0,8,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step435918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435919⟩, True.intro⟩, True.intro⟩, step435920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435921 : Forces 13 101 16 [1,6,0,9,10,14,8,4,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435922 : Forces 13 101 16 [1,6,15,9,10,14,8,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step435923 : Forces 13 101 16 [1,6,0,9,10,14,8,4,15,11,2,3] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step412369 : Forces 13 101 15 [1,6,0,9,10,14,8,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step435921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412370 : Forces 13 101 15 [1,6,0,9,10,0,8,4,14,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step365435 : Forces 13 101 14 [1,6,0,9,10,0,8,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step412367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412368⟩, True.intro⟩, True.intro⟩, step412369⟩, True.intro⟩, True.intro⟩, step412370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282941 : Forces 13 101 13 [1,6,0,9,10,0,8,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365435
  decide +kernel

theorem step194153 : Forces 13 101 12 [1,6,0,9,10,0,8,4,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step282941
  decide +kernel

theorem step121648 : Forces 13 101 11 [1,6,0,9,10,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194150⟩, True.intro⟩, True.intro⟩, step194151⟩, True.intro⟩, True.intro⟩, step194152⟩, step194153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194154 : Forces 13 101 12 [1,6,0,9,0,10,8,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step194155 : Forces 13 101 12 [1,6,11,9,0,10,8,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step365436 : Forces 13 101 14 [1,6,0,9,11,10,8,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step365437 : Forces 13 101 14 [1,6,13,9,11,10,8,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step412371 : Forces 13 101 15 [1,6,0,9,11,10,8,4,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412372 : Forces 13 101 15 [1,6,14,9,11,10,8,4,13,0,2,3] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step412373 : Forces 13 101 15 [1,6,0,9,11,10,8,4,13,14,2,3] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step365438 : Forces 13 101 14 [1,6,0,9,11,10,8,4,13,0,2,3] [] Required := by
  refine splitGap ?_ step412371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365439 : Forces 13 101 14 [1,6,0,9,11,10,8,4,0,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step282942 : Forces 13 101 13 [1,6,0,9,11,10,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365438⟩, step365439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194156 : Forces 13 101 12 [1,6,0,9,11,10,8,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282942
  decide +kernel

theorem step365440 : Forces 13 101 14 [1,6,0,9,0,10,8,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step365441 : Forces 13 101 14 [1,6,13,9,0,10,8,4,11,0,2,3] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step365442 : Forces 13 101 14 [1,6,0,9,13,10,8,4,11,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step365443 : Forces 13 101 14 [1,6,0,9,0,10,8,4,11,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step282943 : Forces 13 101 13 [1,6,0,9,0,10,8,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365441⟩, True.intro⟩, step365442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194157 : Forces 13 101 12 [1,6,0,9,0,10,8,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282943
  decide +kernel

theorem step412374 : Forces 13 101 15 [1,6,0,9,0,10,8,4,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step435924 : Forces 13 101 16 [1,6,14,9,0,10,8,4,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step449572 : Forces 13 101 18 [1,6,14,9,15,10,8,4,0,11,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step449573 : Forces 13 101 18 [1,6,14,9,15,10,8,4,17,11,2,3] [] Required := by
  refine collision 4 7 8 12 33 ?_
  decide +kernel

theorem step445769 : Forces 13 101 17 [1,6,14,9,15,10,8,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step449572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435925 : Forces 13 101 16 [1,6,14,9,15,10,8,4,0,11,2,3] [] Required := by
  refine advance 9 12 ?_ step445769
  decide +kernel

theorem step435926 : Forces 13 101 16 [1,6,14,9,0,10,8,4,15,11,2,3] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step412375 : Forces 13 101 15 [1,6,14,9,0,10,8,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step435924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435927 : Forces 13 101 16 [1,6,0,9,14,10,8,4,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435928 : Forces 13 101 16 [1,6,15,9,14,10,8,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step435929 : Forces 13 101 16 [1,6,0,9,14,10,8,4,15,11,2,3] [] Required := by
  refine collision 4 7 7 11 32 ?_
  decide +kernel

theorem step412376 : Forces 13 101 15 [1,6,0,9,14,10,8,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step435927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412377 : Forces 13 101 15 [1,6,0,9,0,10,8,4,14,11,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step365444 : Forces 13 101 14 [1,6,0,9,0,10,8,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step412374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412375⟩, True.intro⟩, step412376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282944 : Forces 13 101 13 [1,6,0,9,0,10,8,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365444
  decide +kernel

theorem step194158 : Forces 13 101 12 [1,6,0,9,0,10,8,4,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step282944
  decide +kernel

theorem step121649 : Forces 13 101 11 [1,6,0,9,0,10,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194155⟩, True.intro⟩, step194156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194157⟩, step194158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194159 : Forces 13 101 12 [1,6,0,9,0,0,8,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step365445 : Forces 13 101 14 [1,6,11,9,0,0,8,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step365446 : Forces 13 101 14 [1,6,11,9,13,0,8,4,10,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step435930 : Forces 13 101 16 [1,6,11,9,0,13,8,4,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step435931 : Forces 13 101 16 [1,6,11,9,15,13,8,4,10,0,2,3] [] Required := by
  refine collision 2 5 5 9 35 ?_
  decide +kernel

theorem step435932 : Forces 13 101 16 [1,6,11,9,0,13,8,4,10,15,2,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step412378 : Forces 13 101 15 [1,6,11,9,0,13,8,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step435930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365447 : Forces 13 101 14 [1,6,11,9,0,13,8,4,10,0,2,3] [] Required := by
  refine advance 7 9 ?_ step412378
  decide +kernel

theorem step365448 : Forces 13 101 14 [1,6,11,9,0,0,8,4,10,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step282945 : Forces 13 101 13 [1,6,11,9,0,0,8,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365446⟩, step365447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194160 : Forces 13 101 12 [1,6,11,9,0,0,8,4,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282945
  decide +kernel

theorem step365449 : Forces 13 101 14 [1,6,0,9,11,0,8,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step365450 : Forces 13 101 14 [1,6,13,9,11,0,8,4,10,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step435933 : Forces 13 101 16 [1,6,0,9,11,13,8,4,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435934 : Forces 13 101 16 [1,6,15,9,11,13,8,4,10,0,2,3] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step435935 : Forces 13 101 16 [1,6,0,9,11,13,8,4,10,15,2,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step412379 : Forces 13 101 15 [1,6,0,9,11,13,8,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step435933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365451 : Forces 13 101 14 [1,6,0,9,11,13,8,4,10,0,2,3] [] Required := by
  refine advance 7 9 ?_ step412379
  decide +kernel

theorem step365452 : Forces 13 101 14 [1,6,0,9,11,0,8,4,10,13,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step282946 : Forces 13 101 13 [1,6,0,9,11,0,8,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365450⟩, True.intro⟩, True.intro⟩, step365451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194161 : Forces 13 101 12 [1,6,0,9,11,0,8,4,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282946
  decide +kernel

theorem step365453 : Forces 13 101 14 [1,6,0,9,0,11,8,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step365454 : Forces 13 101 14 [1,6,13,9,0,11,8,4,10,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step365455 : Forces 13 101 14 [1,6,0,9,13,11,8,4,10,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step365456 : Forces 13 101 14 [1,6,0,9,0,11,8,4,10,13,2,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step282947 : Forces 13 101 13 [1,6,0,9,0,11,8,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365454⟩, True.intro⟩, step365455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194162 : Forces 13 101 12 [1,6,0,9,0,11,8,4,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282947
  decide +kernel

theorem step194163 : Forces 13 101 12 [1,6,0,9,0,0,8,4,10,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step121650 : Forces 13 101 11 [1,6,0,9,0,0,8,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194160⟩, True.intro⟩, step194161⟩, step194162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121651 : Forces 13 101 11 [1,6,0,9,0,0,8,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step66379 : Forces 13 101 10 [1,6,0,9,0,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121647⟩, True.intro⟩, step121648⟩, step121649⟩, True.intro⟩, True.intro⟩, step121650⟩, step121651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121652 : Forces 13 101 11 [1,6,0,0,9,0,8,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step194164 : Forces 13 101 12 [1,6,10,0,9,0,8,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step365457 : Forces 13 101 14 [1,6,10,11,9,0,8,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365458 : Forces 13 101 14 [1,6,10,11,9,13,8,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step365459 : Forces 13 101 14 [1,6,10,11,9,0,8,4,13,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step412380 : Forces 13 101 15 [1,6,10,11,9,0,8,4,0,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step412381 : Forces 13 101 15 [1,6,10,11,9,14,8,4,0,13,2,3] [] Required := by
  refine priced 4 [(2,p 0x264a50)] ?_
  decide +kernel

theorem step412382 : Forces 13 101 15 [1,6,10,11,9,0,8,4,14,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step365460 : Forces 13 101 14 [1,6,10,11,9,0,8,4,0,13,2,3] [] Required := by
  refine splitGap ?_ step412380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412381⟩, True.intro⟩, True.intro⟩, step412382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282948 : Forces 13 101 13 [1,6,10,11,9,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365458⟩, True.intro⟩, True.intro⟩, step365459⟩, step365460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194165 : Forces 13 101 12 [1,6,10,11,9,0,8,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282948
  decide +kernel

theorem step365461 : Forces 13 101 14 [1,6,10,0,9,11,8,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step365462 : Forces 13 101 14 [1,6,10,13,9,11,8,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step365463 : Forces 13 101 14 [1,6,10,0,9,11,8,4,13,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step365464 : Forces 13 101 14 [1,6,10,0,9,11,8,4,0,13,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step282949 : Forces 13 101 13 [1,6,10,0,9,11,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365463⟩, step365464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194166 : Forces 13 101 12 [1,6,10,0,9,11,8,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282949
  decide +kernel

theorem step365465 : Forces 13 101 14 [1,6,10,0,9,0,8,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step365466 : Forces 13 101 14 [1,6,10,13,9,0,8,4,11,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step412383 : Forces 13 101 15 [1,6,10,0,9,13,8,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412384 : Forces 13 101 15 [1,6,10,14,9,13,8,4,11,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step412385 : Forces 13 101 15 [1,6,10,0,9,13,8,4,11,14,2,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step365467 : Forces 13 101 14 [1,6,10,0,9,13,8,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365468 : Forces 13 101 14 [1,6,10,0,9,0,8,4,11,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step282950 : Forces 13 101 13 [1,6,10,0,9,0,8,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365466⟩, True.intro⟩, step365467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194167 : Forces 13 101 12 [1,6,10,0,9,0,8,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282950
  decide +kernel

theorem step194168 : Forces 13 101 12 [1,6,10,0,9,0,8,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121653 : Forces 13 101 11 [1,6,10,0,9,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194165⟩, True.intro⟩, step194166⟩, True.intro⟩, True.intro⟩, step194167⟩, step194168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194169 : Forces 13 101 12 [1,6,0,10,9,0,8,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step365469 : Forces 13 101 14 [1,6,11,10,9,0,8,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365470 : Forces 13 101 14 [1,6,11,10,9,13,8,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step365471 : Forces 13 101 14 [1,6,11,10,9,0,8,4,13,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step365472 : Forces 13 101 14 [1,6,11,10,9,0,8,4,0,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step282951 : Forces 13 101 13 [1,6,11,10,9,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365470⟩, True.intro⟩, True.intro⟩, step365471⟩, step365472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194170 : Forces 13 101 12 [1,6,11,10,9,0,8,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282951
  decide +kernel

theorem step194171 : Forces 13 101 12 [1,6,0,10,9,11,8,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step365473 : Forces 13 101 14 [1,6,0,10,9,0,8,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step365474 : Forces 13 101 14 [1,6,13,10,9,0,8,4,11,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step412386 : Forces 13 101 15 [1,6,0,10,9,13,8,4,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412387 : Forces 13 101 15 [1,6,14,10,9,13,8,4,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step412388 : Forces 13 101 15 [1,6,0,10,9,13,8,4,11,14,2,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step365475 : Forces 13 101 14 [1,6,0,10,9,13,8,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step412386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412387⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365476 : Forces 13 101 14 [1,6,0,10,9,0,8,4,11,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step282952 : Forces 13 101 13 [1,6,0,10,9,0,8,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365474⟩, True.intro⟩, True.intro⟩, step365475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194172 : Forces 13 101 12 [1,6,0,10,9,0,8,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282952
  decide +kernel

theorem step412389 : Forces 13 101 15 [1,6,0,10,9,0,8,4,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step435936 : Forces 13 101 16 [1,6,14,10,9,0,8,4,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435937 : Forces 13 101 16 [1,6,14,10,9,15,8,4,0,11,2,3] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step435938 : Forces 13 101 16 [1,6,14,10,9,0,8,4,15,11,2,3] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step412390 : Forces 13 101 15 [1,6,14,10,9,0,8,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step435936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435937⟩, True.intro⟩, True.intro⟩, step435938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435939 : Forces 13 101 16 [1,6,0,10,9,14,8,4,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435940 : Forces 13 101 16 [1,6,15,10,9,14,8,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step435941 : Forces 13 101 16 [1,6,0,10,9,14,8,4,15,11,2,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step412391 : Forces 13 101 15 [1,6,0,10,9,14,8,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step435939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412392 : Forces 13 101 15 [1,6,0,10,9,0,8,4,14,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step365477 : Forces 13 101 14 [1,6,0,10,9,0,8,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step412389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412390⟩, True.intro⟩, True.intro⟩, step412391⟩, True.intro⟩, True.intro⟩, step412392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282953 : Forces 13 101 13 [1,6,0,10,9,0,8,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365477
  decide +kernel

theorem step194173 : Forces 13 101 12 [1,6,0,10,9,0,8,4,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step282953
  decide +kernel

theorem step121654 : Forces 13 101 11 [1,6,0,10,9,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194170⟩, True.intro⟩, True.intro⟩, step194171⟩, True.intro⟩, True.intro⟩, step194172⟩, step194173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194174 : Forces 13 101 12 [1,6,0,0,9,10,8,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step194175 : Forces 13 101 12 [1,6,11,0,9,10,8,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step365478 : Forces 13 101 14 [1,6,0,11,9,10,8,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step365479 : Forces 13 101 14 [1,6,13,11,9,10,8,4,0,0,2,3] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step412393 : Forces 13 101 15 [1,6,0,11,9,10,8,4,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412394 : Forces 13 101 15 [1,6,14,11,9,10,8,4,13,0,2,3] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step412395 : Forces 13 101 15 [1,6,0,11,9,10,8,4,13,14,2,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step365480 : Forces 13 101 14 [1,6,0,11,9,10,8,4,13,0,2,3] [] Required := by
  refine splitGap ?_ step412393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412394⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365481 : Forces 13 101 14 [1,6,0,11,9,10,8,4,0,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step282954 : Forces 13 101 13 [1,6,0,11,9,10,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365480⟩, step365481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194176 : Forces 13 101 12 [1,6,0,11,9,10,8,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282954
  decide +kernel

theorem step365482 : Forces 13 101 14 [1,6,0,0,9,10,8,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step365483 : Forces 13 101 14 [1,6,13,0,9,10,8,4,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step365484 : Forces 13 101 14 [1,6,0,13,9,10,8,4,11,0,2,3] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step365485 : Forces 13 101 14 [1,6,0,0,9,10,8,4,11,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step282955 : Forces 13 101 13 [1,6,0,0,9,10,8,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365483⟩, step365484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194177 : Forces 13 101 12 [1,6,0,0,9,10,8,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282955
  decide +kernel

theorem step412396 : Forces 13 101 15 [1,6,0,0,9,10,8,4,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step412397 : Forces 13 101 15 [1,6,14,0,9,10,8,4,0,11,2,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a02108),(1,p 0x2108)] ?_
  decide +kernel

theorem step435942 : Forces 13 101 16 [1,6,0,14,9,10,8,4,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435943 : Forces 13 101 16 [1,6,15,14,9,10,8,4,0,11,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step435944 : Forces 13 101 16 [1,6,0,14,9,10,8,4,15,11,2,3] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step412398 : Forces 13 101 15 [1,6,0,14,9,10,8,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step435942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412399 : Forces 13 101 15 [1,6,0,0,9,10,8,4,14,11,2,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step365486 : Forces 13 101 14 [1,6,0,0,9,10,8,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step412396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412397⟩, step412398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step282956 : Forces 13 101 13 [1,6,0,0,9,10,8,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365486
  decide +kernel

theorem step194178 : Forces 13 101 12 [1,6,0,0,9,10,8,4,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step282956
  decide +kernel

theorem step121655 : Forces 13 101 11 [1,6,0,0,9,10,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194175⟩, step194176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194177⟩, step194178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194179 : Forces 13 101 12 [1,6,0,0,9,0,8,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step365487 : Forces 13 101 14 [1,6,11,0,9,0,8,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step365488 : Forces 13 101 14 [1,6,11,13,9,0,8,4,10,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step365489 : Forces 13 101 14 [1,6,11,0,9,13,8,4,10,0,2,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step365490 : Forces 13 101 14 [1,6,11,0,9,0,8,4,10,13,2,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step282957 : Forces 13 101 13 [1,6,11,0,9,0,8,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365488⟩, True.intro⟩, step365489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194180 : Forces 13 101 12 [1,6,11,0,9,0,8,4,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282957
  decide +kernel

theorem step365491 : Forces 13 101 14 [1,6,0,11,9,0,8,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step365492 : Forces 13 101 14 [1,6,13,11,9,0,8,4,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step365493 : Forces 13 101 14 [1,6,0,11,9,13,8,4,10,0,2,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step365494 : Forces 13 101 14 [1,6,0,11,9,0,8,4,10,13,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step282958 : Forces 13 101 13 [1,6,0,11,9,0,8,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365492⟩, True.intro⟩, True.intro⟩, step365493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194181 : Forces 13 101 12 [1,6,0,11,9,0,8,4,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282958
  decide +kernel

theorem step365495 : Forces 13 101 14 [1,6,0,0,9,11,8,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step365496 : Forces 13 101 14 [1,6,13,0,9,11,8,4,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step365497 : Forces 13 101 14 [1,6,0,13,9,11,8,4,10,0,2,3] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step365498 : Forces 13 101 14 [1,6,0,0,9,11,8,4,10,13,2,3] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step282959 : Forces 13 101 13 [1,6,0,0,9,11,8,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365496⟩, step365497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194182 : Forces 13 101 12 [1,6,0,0,9,11,8,4,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282959
  decide +kernel

theorem step194183 : Forces 13 101 12 [1,6,0,0,9,0,8,4,10,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step121656 : Forces 13 101 11 [1,6,0,0,9,0,8,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194180⟩, step194181⟩, True.intro⟩, step194182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121657 : Forces 13 101 11 [1,6,0,0,9,0,8,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step66380 : Forces 13 101 10 [1,6,0,0,9,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121653⟩, step121654⟩, True.intro⟩, step121655⟩, True.intro⟩, True.intro⟩, step121656⟩, step121657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121658 : Forces 13 101 11 [1,6,0,0,0,9,8,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step121659 : Forces 13 101 11 [1,6,10,0,0,9,8,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step194184 : Forces 13 101 12 [1,6,0,10,0,9,8,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step194185 : Forces 13 101 12 [1,6,11,10,0,9,8,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step194186 : Forces 13 101 12 [1,6,0,10,11,9,8,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step365499 : Forces 13 101 14 [1,6,0,10,0,9,8,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step365500 : Forces 13 101 14 [1,6,13,10,0,9,8,4,11,0,2,3] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step365501 : Forces 13 101 14 [1,6,0,10,13,9,8,4,11,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step365502 : Forces 13 101 14 [1,6,0,10,0,9,8,4,11,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step282960 : Forces 13 101 13 [1,6,0,10,0,9,8,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365500⟩, True.intro⟩, step365501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194187 : Forces 13 101 12 [1,6,0,10,0,9,8,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282960
  decide +kernel

theorem step194188 : Forces 13 101 12 [1,6,0,10,0,9,8,4,0,11,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step121660 : Forces 13 101 11 [1,6,0,10,0,9,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194185⟩, True.intro⟩, step194186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194187⟩, step194188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194189 : Forces 13 101 12 [1,6,0,0,10,9,8,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step194190 : Forces 13 101 12 [1,6,11,0,10,9,8,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step194191 : Forces 13 101 12 [1,6,0,11,10,9,8,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step365503 : Forces 13 101 14 [1,6,0,0,10,9,8,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step365504 : Forces 13 101 14 [1,6,13,0,10,9,8,4,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step365505 : Forces 13 101 14 [1,6,0,13,10,9,8,4,11,0,2,3] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step365506 : Forces 13 101 14 [1,6,0,0,10,9,8,4,11,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step282961 : Forces 13 101 13 [1,6,0,0,10,9,8,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365504⟩, step365505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194192 : Forces 13 101 12 [1,6,0,0,10,9,8,4,11,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282961
  decide +kernel

theorem step194193 : Forces 13 101 12 [1,6,0,0,10,9,8,4,0,11,2,3] [] Required := by
  refine priced 2 [(2,p 0x25291218c6)] ?_
  decide +kernel

theorem step121661 : Forces 13 101 11 [1,6,0,0,10,9,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194190⟩, step194191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194192⟩, step194193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194194 : Forces 13 101 12 [1,6,0,0,0,9,8,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step194195 : Forces 13 101 12 [1,6,11,0,0,9,8,4,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step365507 : Forces 13 101 14 [1,6,0,11,0,9,8,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step365508 : Forces 13 101 14 [1,6,13,11,0,9,8,4,10,0,2,3] [] Required := by
  refine collision 0 4 5 9 31 ?_
  decide +kernel

theorem step365509 : Forces 13 101 14 [1,6,0,11,13,9,8,4,10,0,2,3] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step365510 : Forces 13 101 14 [1,6,0,11,0,9,8,4,10,13,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step282962 : Forces 13 101 13 [1,6,0,11,0,9,8,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365508⟩, True.intro⟩, step365509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194196 : Forces 13 101 12 [1,6,0,11,0,9,8,4,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282962
  decide +kernel

theorem step365511 : Forces 13 101 14 [1,6,0,0,11,9,8,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step365512 : Forces 13 101 14 [1,6,13,0,11,9,8,4,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step435945 : Forces 13 101 16 [1,6,0,13,11,9,8,4,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step435946 : Forces 13 101 16 [1,6,15,13,11,9,8,4,10,0,2,3] [] Required := by
  refine collision 0 3 6 9 22 ?_
  decide +kernel

theorem step435947 : Forces 13 101 16 [1,6,0,13,11,9,8,4,10,15,2,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step412400 : Forces 13 101 15 [1,6,0,13,11,9,8,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step435945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365513 : Forces 13 101 14 [1,6,0,13,11,9,8,4,10,0,2,3] [] Required := by
  refine advance 7 9 ?_ step412400
  decide +kernel

theorem step365514 : Forces 13 101 14 [1,6,0,0,11,9,8,4,10,13,2,3] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step282963 : Forces 13 101 13 [1,6,0,0,11,9,8,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365512⟩, step365513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194197 : Forces 13 101 12 [1,6,0,0,11,9,8,4,10,0,2,3] [] Required := by
  refine advance 6 8 ?_ step282963
  decide +kernel

theorem step194198 : Forces 13 101 12 [1,6,0,0,0,9,8,4,10,11,2,3] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step121662 : Forces 13 101 11 [1,6,0,0,0,9,8,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194195⟩, step194196⟩, step194197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121663 : Forces 13 101 11 [1,6,0,0,0,9,8,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step66381 : Forces 13 101 10 [1,6,0,0,0,9,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121659⟩, step121660⟩, step121661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121662⟩, step121663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66382 : Forces 13 101 10 [1,6,0,0,0,0,8,4,9,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0x326292314818a39344d2c518828c2),(435,p 0x326292314816a39344d2c418820c2),(3043,p 0x1a59218c6)] ?_
  decide +kernel

theorem step66383 : Forces 13 101 10 [1,6,0,0,0,0,8,4,0,9,2,3] [] Required := by
  refine priced 10005 [(556,p 0x19312818939344f2c418820c2),(277,p 0x12948f2c91c318818c2),(2223,p 0x25291e59218c6),(277,p 0x94a459218c6),(2778,p 0x59218c6)] ?_
  decide +kernel

theorem step31325 : Forces 13 101 9 [1,6,0,0,0,0,8,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66378⟩, step66379⟩, step66380⟩, step66381⟩, True.intro⟩, True.intro⟩, step66382⟩, step66383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66384 : Forces 13 101 10 [1,6,0,0,0,0,0,4,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
