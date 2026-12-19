import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62703 : Forces 13 101 10 [1,3,0,0,0,0,7,5,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step62704 : Forces 13 101 10 [1,3,9,0,0,0,7,5,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step115756 : Forces 13 101 11 [1,3,0,9,0,0,7,5,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step115757 : Forces 13 101 11 [1,3,10,9,0,0,7,5,0,0,2,6] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step183933 : Forces 13 101 12 [1,3,0,9,10,0,7,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step183934 : Forces 13 101 12 [1,3,11,9,10,0,7,5,0,0,2,6] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271e318a)] ?_
  decide +kernel

theorem step359508 : Forces 13 101 14 [1,3,0,9,10,11,7,5,0,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step359509 : Forces 13 101 14 [1,3,13,9,10,11,7,5,0,0,2,6] [] Required := by
  refine priced 3 [(1,p 0x194c94a04a4e)] ?_
  decide +kernel

theorem step359510 : Forces 13 101 14 [1,3,0,9,10,11,7,5,13,0,2,6] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step359511 : Forces 13 101 14 [1,3,0,9,10,11,7,5,0,13,2,6] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step271621 : Forces 13 101 13 [1,3,0,9,10,11,7,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step359508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359510⟩, step359511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183935 : Forces 13 101 12 [1,3,0,9,10,11,7,5,0,0,2,6] [] Required := by
  refine advance 6 8 ?_ step271621
  decide +kernel

theorem step183936 : Forces 13 101 12 [1,3,0,9,10,0,7,5,11,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step183937 : Forces 13 101 12 [1,3,0,9,10,0,7,5,0,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115758 : Forces 13 101 11 [1,3,0,9,10,0,7,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183934⟩, True.intro⟩, True.intro⟩, step183935⟩, True.intro⟩, True.intro⟩, step183936⟩, step183937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183938 : Forces 13 101 12 [1,3,0,9,0,10,7,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step183939 : Forces 13 101 12 [1,3,11,9,0,10,7,5,0,0,2,6] [] Required := by
  refine priced 10002 [(345,p 0xcb262502d2712931118a40a51852882942),(1724,p 0xca64a5025271a2948),(345,p 0x6532528162948)] ?_
  decide +kernel

theorem step359512 : Forces 13 101 14 [1,3,0,9,11,10,7,5,0,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step359513 : Forces 13 101 14 [1,3,13,9,11,10,7,5,0,0,2,6] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step359514 : Forces 13 101 14 [1,3,0,9,11,10,7,5,13,0,2,6] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step359515 : Forces 13 101 14 [1,3,0,9,11,10,7,5,0,13,2,6] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step271622 : Forces 13 101 13 [1,3,0,9,11,10,7,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step359512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359514⟩, step359515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183940 : Forces 13 101 12 [1,3,0,9,11,10,7,5,0,0,2,6] [] Required := by
  refine advance 6 8 ?_ step271622
  decide +kernel

theorem step359516 : Forces 13 101 14 [1,3,0,9,0,10,7,5,11,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step359517 : Forces 13 101 14 [1,3,13,9,0,10,7,5,11,0,2,6] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step359518 : Forces 13 101 14 [1,3,0,9,13,10,7,5,11,0,2,6] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step359519 : Forces 13 101 14 [1,3,0,9,0,10,7,5,11,13,2,6] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step271623 : Forces 13 101 13 [1,3,0,9,0,10,7,5,11,0,2,6] [] Required := by
  refine splitGap ?_ step359516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359517⟩, True.intro⟩, step359518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183941 : Forces 13 101 12 [1,3,0,9,0,10,7,5,11,0,2,6] [] Required := by
  refine advance 6 8 ?_ step271623
  decide +kernel

theorem step409328 : Forces 13 101 15 [1,3,0,9,0,10,7,5,0,11,2,6] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409329 : Forces 13 101 15 [1,3,14,9,0,10,7,5,0,11,2,6] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step434480 : Forces 13 101 16 [1,3,0,9,14,10,7,5,0,11,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434481 : Forces 13 101 16 [1,3,15,9,14,10,7,5,0,11,2,6] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step434482 : Forces 13 101 16 [1,3,0,9,14,10,7,5,15,11,2,6] [] Required := by
  refine collision 3 6 7 11 33 ?_
  decide +kernel

theorem step409330 : Forces 13 101 15 [1,3,0,9,14,10,7,5,0,11,2,6] [] Required := by
  refine splitGap ?_ step434480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409331 : Forces 13 101 15 [1,3,0,9,0,10,7,5,14,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step359520 : Forces 13 101 14 [1,3,0,9,0,10,7,5,0,11,2,6] [] Required := by
  refine splitGap ?_ step409328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409329⟩, True.intro⟩, step409330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271624 : Forces 13 101 13 [1,3,0,9,0,10,7,5,0,11,2,6] [] Required := by
  refine advance 9 11 ?_ step359520
  decide +kernel

theorem step183942 : Forces 13 101 12 [1,3,0,9,0,10,7,5,0,11,2,6] [] Required := by
  refine advance 6 8 ?_ step271624
  decide +kernel

theorem step115759 : Forces 13 101 11 [1,3,0,9,0,10,7,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183939⟩, True.intro⟩, step183940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183941⟩, step183942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115760 : Forces 13 101 11 [1,3,0,9,0,0,7,5,10,0,2,6] [] Required := by
  refine priced 10001 [(811,p 0x19314918a40b51c9a239482c518828c2),(270,p 0x64a52489a294824418820c2),(1081,p 0x34529418c6)] ?_
  decide +kernel

theorem step115761 : Forces 13 101 11 [1,3,0,9,0,0,7,5,0,10,2,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step62705 : Forces 13 101 10 [1,3,0,9,0,0,7,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step115756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115757⟩, True.intro⟩, step115758⟩, step115759⟩, True.intro⟩, True.intro⟩, step115760⟩, step115761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115762 : Forces 13 101 11 [1,3,0,0,9,0,7,5,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step115763 : Forces 13 101 11 [1,3,10,0,9,0,7,5,0,0,2,6] [] Required := by
  refine priced 2 [(1,p 0xb9294863182108),(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step183943 : Forces 13 101 12 [1,3,0,10,9,0,7,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step183944 : Forces 13 101 12 [1,3,11,10,9,0,7,5,0,0,2,6] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271e318a)] ?_
  decide +kernel

theorem step359521 : Forces 13 101 14 [1,3,0,10,9,11,7,5,0,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step359522 : Forces 13 101 14 [1,3,13,10,9,11,7,5,0,0,2,6] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step359523 : Forces 13 101 14 [1,3,0,10,9,11,7,5,13,0,2,6] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step409332 : Forces 13 101 15 [1,3,0,10,9,11,7,5,0,13,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409333 : Forces 13 101 15 [1,3,14,10,9,11,7,5,0,13,2,6] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step409334 : Forces 13 101 15 [1,3,0,10,9,11,7,5,14,13,2,6] [] Required := by
  refine collision 4 7 8 10 27 ?_
  decide +kernel

theorem step359524 : Forces 13 101 14 [1,3,0,10,9,11,7,5,0,13,2,6] [] Required := by
  refine splitGap ?_ step409332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271625 : Forces 13 101 13 [1,3,0,10,9,11,7,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step359521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359523⟩, step359524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183945 : Forces 13 101 12 [1,3,0,10,9,11,7,5,0,0,2,6] [] Required := by
  refine advance 6 8 ?_ step271625
  decide +kernel

theorem step183946 : Forces 13 101 12 [1,3,0,10,9,0,7,5,11,0,2,6] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0x64c5245a904c831439882c518828c2)] ?_
  decide +kernel

theorem step183947 : Forces 13 101 12 [1,3,0,10,9,0,7,5,0,11,2,6] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step115764 : Forces 13 101 11 [1,3,0,10,9,0,7,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183944⟩, True.intro⟩, True.intro⟩, step183945⟩, True.intro⟩, True.intro⟩, step183946⟩, step183947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183948 : Forces 13 101 12 [1,3,0,0,9,10,7,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183949 : Forces 13 101 12 [1,3,11,0,9,10,7,5,0,0,2,6] [] Required := by
  refine priced 4 [(1,p 0x6532528162106),(1,p 0x154c94a02108)] ?_
  decide +kernel

theorem step359525 : Forces 13 101 14 [1,3,0,11,9,10,7,5,0,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step359526 : Forces 13 101 14 [1,3,13,11,9,10,7,5,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step359527 : Forces 13 101 14 [1,3,0,11,9,10,7,5,13,0,2,6] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step359528 : Forces 13 101 14 [1,3,0,11,9,10,7,5,0,13,2,6] [] Required := by
  refine priced 5002 [(278,p 0xc98940b49c4a4c2c518828c2),(833,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step271626 : Forces 13 101 13 [1,3,0,11,9,10,7,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step359525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359527⟩, step359528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183950 : Forces 13 101 12 [1,3,0,11,9,10,7,5,0,0,2,6] [] Required := by
  refine advance 6 8 ?_ step271626
  decide +kernel

theorem step183951 : Forces 13 101 12 [1,3,0,0,9,10,7,5,11,0,2,6] [] Required := by
  refine priced 10004 [(345,p 0x326292314816a39134618830c2),(460,p 0x326292314816a38f2c518828c2),(574,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step183952 : Forces 13 101 12 [1,3,0,0,9,10,7,5,0,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step115765 : Forces 13 101 11 [1,3,0,0,9,10,7,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183949⟩, step183950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183951⟩, step183952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115766 : Forces 13 101 11 [1,3,0,0,9,0,7,5,10,0,2,6] [] Required := by
  refine priced 9999 [(794,p 0x19314918a40b51c992628f2c518828c2),(158,p 0xc98a48b520990628f2c518828c2),(159,p 0xe63091c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step115767 : Forces 13 101 11 [1,3,0,0,9,0,7,5,0,10,2,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step62706 : Forces 13 101 10 [1,3,0,0,9,0,7,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step115762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115763⟩, step115764⟩, True.intro⟩, step115765⟩, True.intro⟩, True.intro⟩, step115766⟩, step115767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115768 : Forces 13 101 11 [1,3,0,0,0,9,7,5,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step115769 : Forces 13 101 11 [1,3,10,0,0,9,7,5,0,0,2,6] [] Required := by
  refine priced 11 [(1,p 0xca64a5025271a58841842082102),(2,p 0x65325281a2908),(2,p 0x5532528162108)] ?_
  decide +kernel

theorem step183953 : Forces 13 101 12 [1,3,0,10,0,9,7,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step183954 : Forces 13 101 12 [1,3,11,10,0,9,7,5,0,0,2,6] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step183955 : Forces 13 101 12 [1,3,0,10,11,9,7,5,0,0,2,6] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step183956 : Forces 13 101 12 [1,3,0,10,0,9,7,5,11,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step409335 : Forces 13 101 15 [1,3,0,10,0,9,7,5,0,11,2,6] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409336 : Forces 13 101 15 [1,3,14,10,0,9,7,5,0,11,2,6] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step434483 : Forces 13 101 16 [1,3,0,10,14,9,7,5,0,11,2,6] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434484 : Forces 13 101 16 [1,3,15,10,14,9,7,5,0,11,2,6] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step434485 : Forces 13 101 16 [1,3,0,10,14,9,7,5,15,11,2,6] [] Required := by
  refine collision 3 6 7 11 33 ?_
  decide +kernel

theorem step409337 : Forces 13 101 15 [1,3,0,10,14,9,7,5,0,11,2,6] [] Required := by
  refine splitGap ?_ step434483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409338 : Forces 13 101 15 [1,3,0,10,0,9,7,5,14,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step359529 : Forces 13 101 14 [1,3,0,10,0,9,7,5,0,11,2,6] [] Required := by
  refine splitGap ?_ step409335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409336⟩, True.intro⟩, step409337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271627 : Forces 13 101 13 [1,3,0,10,0,9,7,5,0,11,2,6] [] Required := by
  refine advance 9 11 ?_ step359529
  decide +kernel

theorem step183957 : Forces 13 101 12 [1,3,0,10,0,9,7,5,0,11,2,6] [] Required := by
  refine advance 6 8 ?_ step271627
  decide +kernel

theorem step115770 : Forces 13 101 11 [1,3,0,10,0,9,7,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183954⟩, True.intro⟩, step183955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183956⟩, step183957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183958 : Forces 13 101 12 [1,3,0,0,10,9,7,5,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183959 : Forces 13 101 12 [1,3,11,0,10,9,7,5,0,0,2,6] [] Required := by
  refine priced 4 [(1,p 0x6532528162106),(1,p 0x154c94a02108)] ?_
  decide +kernel

theorem step183960 : Forces 13 101 12 [1,3,0,11,10,9,7,5,0,0,2,6] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step183961 : Forces 13 101 12 [1,3,0,0,10,9,7,5,11,0,2,6] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step183962 : Forces 13 101 12 [1,3,0,0,10,9,7,5,0,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step115771 : Forces 13 101 11 [1,3,0,0,10,9,7,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step183958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183959⟩, step183960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183961⟩, step183962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115772 : Forces 13 101 11 [1,3,0,0,0,9,7,5,10,0,2,6] [] Required := by
  refine priced 10000 [(545,p 0xc98a48c5205a8e4d12c518828c2),(728,p 0x325a923cb24418820c2),(182,p 0x5a943491c318818c2),(181,p 0x59218c6)] ?_
  decide +kernel

theorem step115773 : Forces 13 101 11 [1,3,0,0,0,9,7,5,0,10,2,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step62707 : Forces 13 101 10 [1,3,0,0,0,9,7,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step115768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115769⟩, step115770⟩, step115771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115772⟩, step115773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62708 : Forces 13 101 10 [1,3,0,0,0,0,7,5,9,0,2,6] [] Required := by
  refine priced 10001 [(741,p 0x326292314816a3934cf2c518828c2),(370,p 0xc96a4913cb24418820c2),(370,p 0xf2c91c318818c2)] ?_
  decide +kernel

theorem step62709 : Forces 13 101 10 [1,3,0,0,0,0,7,5,0,9,2,6] [] Required := by
  refine priced 10003 [(741,p 0x19312816939344f2c518828c2),(1111,p 0x12948f2c91c318818c2),(1111,p 0x6962108)] ?_
  decide +kernel

theorem step29467 : Forces 13 101 9 [1,3,0,0,0,0,7,5,0,0,2,6] [] Required := by
  refine splitGap ?_ step62703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62704⟩, step62705⟩, step62706⟩, step62707⟩, True.intro⟩, True.intro⟩, step62708⟩, step62709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13569 : Forces 13 101 8 [1,3,0,0,0,0,7,5,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29467
  decide +kernel

theorem step13570 : Forces 13 101 8 [1,3,0,0,0,0,0,5,7,0,2,6] [] Required := by
  refine priced 9999 [(440,p 0x64c524629055344f2c518828c2),(566,p 0x64c52462904d344d2c518828c2),(63,p 0x64c5245a904d344b24418820c2),(189,p 0x44f2c91c318818c2)] ?_
  decide +kernel

theorem step13571 : Forces 13 101 8 [1,3,0,0,0,0,0,5,0,7,2,6] [] Required := by
  refine priced 9 [(1,p 0x3262504d144d2c418820c2),(2,p 0x79a59218c6)] ?_
  decide +kernel

theorem step6408 : Forces 13 101 7 [1,3,0,0,0,0,0,0,5,0,2,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62cc98a4994d344f2c518828c2),(1,p 0x64c62cc98a4934d13cd24418820c2),(1,p 0x19318b18a51344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step6409 : Forces 13 101 7 [1,3,6,0,0,0,0,0,5,0,2,0] [] Required := by
  refine priced 9999 [(169,p 0x32631664c524ca69a278c41852082902),(170,p 0x32631664c524ba689e68a41852082902),(254,p 0x32631664c524ba689e68a41842082102),(339,p 0x32631664c5249a689e68841842082102),(85,p 0x32631664c5249a689e58841842082102),(169,p 0x32631664c5249a679e58841842082102),(1526,p 0xc98c58a52889e6962108),(1017,p 0x19318b2279a294a)] ?_
  decide +kernel

theorem step6410 : Forces 13 101 7 [1,3,0,6,0,0,0,0,5,0,2,0] [] Required := by
  refine priced 10000 [(667,p 0x32631664c524ca69a239482c518828c2),(666,p 0x32631664c5249a689e314824418820c2),(4000,p 0x6318)] ?_
  decide +kernel

theorem step13572 : Forces 13 101 8 [1,3,0,0,6,0,0,0,5,0,2,0] [7] Required := by
  refine priced 18 [(1,p 0x32631664c524ca6990628f2c518828c2),(1,p 0x32631664c5249a688e628d24418820c2),(1,p 0xc98c58c5289a278c628b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step13573 : Forces 13 101 8 [1,3,7,0,6,0,0,0,5,0,2,0] [] Required := by
  refine priced 10000 [(294,p 0x19318b3262926554c931478c41852082902),(294,p 0x19318b3262925d344831478a41852082902),(294,p 0x19318b3262925d344831468a41852082902),(589,p 0x19318b3252924d13c73142908),(3823,p 0x6318)] ?_
  decide +kernel

theorem step13574 : Forces 13 101 8 [1,3,0,7,6,0,0,0,5,0,2,0] [] Required := by
  refine priced 10000 [(294,p 0x19318b3262926554c9314398834518828c2),(294,p 0x19318b3262925d344831439882c518828c2),(294,p 0x19318b3262925d344831431882c518828c2),(589,p 0xc98c59929492689e398a1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step13575 : Forces 13 101 8 [1,3,0,0,6,7,0,0,5,0,2,0] [] Required := by
  refine priced 10004 [(259,p 0x19318b3262926572ce612728f34618830c2),(294,p 0x19318b32629265724e610728f34618830c2),(449,p 0x19318b3262924d320e60e728d24418820c2),(121,p 0xc98c5992d492678e73091c318818c2),(103,p 0xc98c58a52889e39cc1c318818c2)] ?_
  decide +kernel

theorem step13576 : Forces 13 101 8 [1,3,0,0,6,0,7,0,5,0,2,0] [] Required := by
  refine priced 10005 [(455,p 0x19318b3262925cb41c992628f2c518828c2),(909,p 0x19318b3262924c941c88e628d24418820c2)] ?_
  decide +kernel

theorem step13577 : Forces 13 101 8 [1,3,0,0,6,0,0,7,5,0,2,0] [] Required := by
  refine priced 10000 [(833,p 0x19318b326292314826990628f2c518828c2),(834,p 0x326316314a2278c628b1c318818c2),(3333,p 0x6318)] ?_
  decide +kernel

theorem step13578 : Forces 13 101 8 [1,3,0,0,6,0,0,0,5,7,2,0] [] Required := by
  refine priced 18 [(1,p 0x19318b18c50c624ca6990628f2c518828c2),(1,p 0x19318b18c50c6249a688e628d24418820c2),(1,p 0xc98c58c6289a278c628b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step29468 : Forces 13 101 9 [1,3,0,0,6,0,0,0,5,0,2,7] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step29469 : Forces 13 101 9 [1,3,8,0,6,0,0,0,5,0,2,7] [] Required := by
  refine priced 10000 [(106,p 0x3262926574c931478c41862083102),(107,p 0x3262926574c931468c41852082902),(425,p 0x3262925d34c731468a41852082902),(107,p 0x3262925d34c731468a41842082102),(425,p 0x3262925d344731468a41842082102),(1277,p 0x1e318c)] ?_
  decide +kernel

theorem step29470 : Forces 13 101 9 [1,3,0,8,6,0,0,0,5,0,2,7] [] Required := by
  refine priced 9997 [(816,p 0x3262926554c8314398834518828c2),(204,p 0x3262925533c731439882c518828c2),(204,p 0x54a52479a318a),(205,p 0x1e318c)] ?_
  decide +kernel

theorem step29471 : Forces 13 101 9 [1,3,0,0,6,8,0,0,5,0,2,7] [] Required := by
  refine priced 10003 [(667,p 0x32629265524e612728f34618830c2),(666,p 0x325a924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step115774 : Forces 13 101 11 [1,3,0,0,6,0,8,0,5,0,2,7] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step115775 : Forces 13 101 11 [1,3,10,0,6,0,8,0,5,0,2,7] [] Required := by
  refine priced 10002 [(857,p 0x1931492e4a0e4c831468a41852082902),(286,p 0x193149264a0e3c731458841842082102),(286,p 0x64b524992838f1cc5162106)] ?_
  decide +kernel

theorem step115776 : Forces 13 101 11 [1,3,0,10,6,0,8,0,5,0,2,7] [] Required := by
  refine priced 16 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x1931492a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step115777 : Forces 13 101 11 [1,3,0,0,6,10,8,0,5,0,2,7] [] Required := by
  refine priced 10000 [(270,p 0x193149325a0e250612828f34618830c2),(541,p 0x1931492e4a0e250610828f2c518828c2),(540,p 0x64b524990838b1c318818c2)] ?_
  decide +kernel

theorem step115778 : Forces 13 101 11 [1,3,0,0,6,0,8,10,5,0,2,7] [] Required := by
  refine priced 9999 [(794,p 0x19314918a40b51c992628f2c518828c2),(158,p 0xc98a48b520990628f2c518828c2),(159,p 0xe63091c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step115779 : Forces 13 101 11 [1,3,0,0,6,0,8,0,5,10,2,7] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step62710 : Forces 13 101 10 [1,3,0,0,6,0,8,0,5,0,2,7] [] Required := by
  refine splitGap ?_ step115774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115775⟩, step115776⟩, True.intro⟩, step115777⟩, True.intro⟩, step115778⟩, True.intro⟩, step115779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29472 : Forces 13 101 9 [1,3,0,0,6,0,8,0,5,0,2,7] [] Required := by
  refine advance 10 12 ?_ step62710
  decide +kernel

theorem step29473 : Forces 13 101 9 [1,3,0,0,6,0,0,8,5,0,2,7] [] Required := by
  refine priced 9996 [(345,p 0x32629231482e990628f2c518828c2),(345,p 0x326292314826990628f2c518828c2),(344,p 0x326292314826990628d2c518828c2)] ?_
  decide +kernel

theorem step29474 : Forces 13 101 9 [1,3,0,0,6,0,0,0,5,8,2,7] [] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step13579 : Forces 13 101 8 [1,3,0,0,6,0,0,0,5,0,2,7] [] Required := by
  refine splitGap ?_ step29468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29469⟩, step29470⟩, True.intro⟩, step29471⟩, step29472⟩, step29473⟩, True.intro⟩, step29474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6411 : Forces 13 101 7 [1,3,0,0,6,0,0,0,5,0,2,0] [] Required := by
  refine splitGap ?_ step13572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13573⟩, step13574⟩, True.intro⟩, step13575⟩, step13576⟩, step13577⟩, True.intro⟩, step13578⟩, True.intro⟩, step13579⟩
  decide +kernel

theorem step13580 : Forces 13 101 8 [1,3,0,0,0,6,0,0,5,0,2,0] [7] Required := by
  refine priced 18 [(1,p 0x32631664c524ca649cc44f2c518828c2),(1,p 0x32631664c5249a641cc3cd24418820c2),(1,p 0xc98c58c5289a239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step13581 : Forces 13 101 8 [1,3,7,0,0,6,0,0,5,0,2,0] [] Required := by
  refine priced 10001 [(375,p 0x19318b32629265728e62678c41862083102),(42,p 0x19318b32629265324e62668c41852082902),(83,p 0x19318b3262925d324e62668c41852082902),(42,p 0x19318b3262925d320e61e68841842082102),(583,p 0x19318b3262924d320e61e68841842082102),(125,p 0x19318b325a924cf1ce61a2108)] ?_
  decide +kernel

theorem step13582 : Forces 13 101 8 [1,3,0,7,0,6,0,0,5,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x19318b32629265724e622414834518828c2),(117,p 0x19318b3262925d320e61e39482c518820c2),(118,p 0x19318b3262924d320e61e39482c418820c2),(118,p 0x19318b3262924d320e61e314824418820c2),(117,p 0x19318b3262924d120e61e314824418820c2),(353,p 0x19318b325a924d120e61a314824418820c2),(1177,p 0x326316),(2353,p 0x6318)] ?_
  decide +kernel

theorem step13583 : Forces 13 101 8 [1,3,0,0,7,6,0,0,5,0,2,0] [] Required := by
  refine priced 10004 [(259,p 0x19318b3262926572ce612728f34618830c2),(294,p 0x19318b32629265724e610728f34618830c2),(449,p 0x19318b3262924d320e60e728d24418820c2),(121,p 0xc98c5992d492678e73091c318818c2),(103,p 0xc98c58a52889e39cc1c318818c2)] ?_
  decide +kernel

theorem step13584 : Forces 13 101 8 [1,3,0,0,0,6,7,0,5,0,2,0] [] Required := by
  refine priced 10007 [(237,p 0x19318b32629264c41c620c5d33c718838c2),(946,p 0x19318b3262924c941c420c3cd24418820c2),(60,p 0x19318b325a924c941c420c3c91c318818c2),(118,p 0xc630294a)] ?_
  decide +kernel

theorem step13585 : Forces 13 101 8 [1,3,0,0,0,6,0,7,5,0,2,0] [] Required := by
  refine priced 10001 [(857,p 0x19318b32629231482649cc44f2c518828c2),(286,p 0x19318b3262922d482649cc44b24418820c2)] ?_
  decide +kernel

theorem step13586 : Forces 13 101 8 [1,3,0,0,0,6,0,0,5,7,2,0] [] Required := by
  refine priced 18 [(1,p 0x19318b18c50c624ca649cc44f2c518828c2),(1,p 0x19318b18c50c6249a641cc3cd24418820c2),(1,p 0xc98c58c6289a239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step29475 : Forces 13 101 9 [1,3,0,0,0,6,0,0,5,0,2,7] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step29476 : Forces 13 101 9 [1,3,8,0,0,6,0,0,5,0,2,7] [] Required := by
  refine priced 10002 [(1429,p 0x325a924d11ce61a58841842082102),(2857,p 0x52944cf1ce61a2108)] ?_
  decide +kernel

theorem step29477 : Forces 13 101 9 [1,3,0,8,0,6,0,0,5,0,2,7] [] Required := by
  refine priced 10002 [(238,p 0x32629265324e622394834618830c2),(60,p 0x32629265324e61e394834518820c2),(59,p 0x3262925d324e61e394834518820c2),(387,p 0x3262925d324e61e39482c418820c2),(149,p 0x32629255324e61e39482c418820c2),(208,p 0x32629255324e61e394824418820c2),(119,p 0x32629255324e61e314824418820c2),(60,p 0x32629254f1ce61a314824418820c2)] ?_
  decide +kernel

theorem step29478 : Forces 13 101 9 [1,3,0,0,8,6,0,0,5,0,2,7] [] Required := by
  refine priced 10003 [(556,p 0x32629265724e612728f34618830c2),(370,p 0x3262924d320e60e728d24418820c2),(185,p 0x325a924d11ce60e728b1c318818c2),(185,p 0x172d492678e73091c318818c2)] ?_
  decide +kernel

theorem step29479 : Forces 13 101 9 [1,3,0,0,0,6,8,0,5,0,2,7] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step29480 : Forces 13 101 9 [1,3,0,0,0,6,0,8,5,0,2,7] [] Required := by
  refine priced 10002 [(154,p 0x32629231482a49cc4cf34618830c2),(461,p 0x32629231482649cc44d34518828c2),(539,p 0x3262922d482649cc44d24418820c2),(308,p 0x739c18c6)] ?_
  decide +kernel

theorem step29481 : Forces 13 101 9 [1,3,0,0,0,6,0,0,5,8,2,7] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step13587 : Forces 13 101 8 [1,3,0,0,0,6,0,0,5,0,2,7] [] Required := by
  refine splitGap ?_ step29475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29476⟩, step29477⟩, step29478⟩, True.intro⟩, step29479⟩, step29480⟩, True.intro⟩, step29481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6412 : Forces 13 101 7 [1,3,0,0,0,6,0,0,5,0,2,0] [] Required := by
  refine splitGap ?_ step13580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13581⟩, step13582⟩, step13583⟩, True.intro⟩, step13584⟩, step13585⟩, True.intro⟩, step13586⟩, True.intro⟩, step13587⟩
  decide +kernel

end Pure13L101
