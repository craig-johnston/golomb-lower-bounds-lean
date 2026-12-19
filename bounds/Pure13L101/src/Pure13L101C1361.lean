import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step81583 : Forces 13 101 10 [1,4,0,0,0,0,7,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step81584 : Forces 13 101 10 [1,4,9,0,0,0,7,3,0,0,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x32992940949c89a58841842082102),(1111,p 0x174c94a07962108),(1111,p 0x174c94a06962108),(1111,p 0x154c94a06962108),(1112,p 0xa5286962108),(2222,p 0x294a)] ?_
  decide +kernel

theorem step220509 : Forces 13 101 12 [1,4,0,9,0,0,7,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step313727 : Forces 13 101 13 [1,4,11,9,0,0,7,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step384288 : Forces 13 101 14 [1,4,11,9,12,0,7,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step384289 : Forces 13 101 14 [1,4,11,9,12,13,7,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step384290 : Forces 13 101 14 [1,4,11,9,12,0,7,3,13,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step384291 : Forces 13 101 14 [1,4,11,9,12,0,7,3,0,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step313728 : Forces 13 101 13 [1,4,11,9,12,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384289⟩, True.intro⟩, True.intro⟩, step384290⟩, step384291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313729 : Forces 13 101 13 [1,4,11,9,0,12,7,3,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0xca64a5025271e2948),(1,p 0xca64a5025271a2948),(1,p 0xca64a502527162948),(1,p 0x5d32528162948)] ?_
  decide +kernel

theorem step313730 : Forces 13 101 13 [1,4,11,9,0,0,7,3,12,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step313731 : Forces 13 101 13 [1,4,11,9,0,0,7,3,0,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step220510 : Forces 13 101 12 [1,4,11,9,0,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313728⟩, step313729⟩, True.intro⟩, True.intro⟩, step313730⟩, step313731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313732 : Forces 13 101 13 [1,4,0,9,11,0,7,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384292 : Forces 13 101 14 [1,4,12,9,11,0,7,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step384293 : Forces 13 101 14 [1,4,12,9,11,13,7,3,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step384294 : Forces 13 101 14 [1,4,12,9,11,0,7,3,13,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step384295 : Forces 13 101 14 [1,4,12,9,11,0,7,3,0,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step313733 : Forces 13 101 13 [1,4,12,9,11,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384293⟩, True.intro⟩, True.intro⟩, step384294⟩, step384295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384296 : Forces 13 101 14 [1,4,0,9,11,12,7,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step384297 : Forces 13 101 14 [1,4,13,9,11,12,7,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step384298 : Forces 13 101 14 [1,4,0,9,11,12,7,3,13,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step384299 : Forces 13 101 14 [1,4,0,9,11,12,7,3,0,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step313734 : Forces 13 101 13 [1,4,0,9,11,12,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384298⟩, step384299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384300 : Forces 13 101 14 [1,4,0,9,11,0,7,3,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step384301 : Forces 13 101 14 [1,4,13,9,11,0,7,3,12,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step384302 : Forces 13 101 14 [1,4,0,9,11,13,7,3,12,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step384303 : Forces 13 101 14 [1,4,0,9,11,0,7,3,12,13,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step313735 : Forces 13 101 13 [1,4,0,9,11,0,7,3,12,0,6,2] [] Required := by
  refine splitGap ?_ step384300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384301⟩, True.intro⟩, True.intro⟩, step384302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313736 : Forces 13 101 13 [1,4,0,9,11,0,7,3,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step220511 : Forces 13 101 12 [1,4,0,9,11,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313733⟩, True.intro⟩, True.intro⟩, step313734⟩, True.intro⟩, True.intro⟩, step313735⟩, step313736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313737 : Forces 13 101 13 [1,4,0,9,0,11,7,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step313738 : Forces 13 101 13 [1,4,12,9,0,11,7,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step313739 : Forces 13 101 13 [1,4,0,9,12,11,7,3,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step384304 : Forces 13 101 14 [1,4,0,9,0,11,7,3,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step384305 : Forces 13 101 14 [1,4,13,9,0,11,7,3,12,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step384306 : Forces 13 101 14 [1,4,0,9,13,11,7,3,12,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step384307 : Forces 13 101 14 [1,4,0,9,0,11,7,3,12,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step313740 : Forces 13 101 13 [1,4,0,9,0,11,7,3,12,0,6,2] [] Required := by
  refine splitGap ?_ step384304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384305⟩, True.intro⟩, step384306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313741 : Forces 13 101 13 [1,4,0,9,0,11,7,3,0,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step220512 : Forces 13 101 12 [1,4,0,9,0,11,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313738⟩, True.intro⟩, step313739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313740⟩, step313741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313742 : Forces 13 101 13 [1,4,0,9,0,0,7,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step313743 : Forces 13 101 13 [1,4,12,9,0,0,7,3,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step313744 : Forces 13 101 13 [1,4,0,9,12,0,7,3,11,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step384308 : Forces 13 101 14 [1,4,0,9,0,12,7,3,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step384309 : Forces 13 101 14 [1,4,13,9,0,12,7,3,11,0,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step384310 : Forces 13 101 14 [1,4,0,9,13,12,7,3,11,0,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step384311 : Forces 13 101 14 [1,4,0,9,0,12,7,3,11,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step313745 : Forces 13 101 13 [1,4,0,9,0,12,7,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step384308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384309⟩, True.intro⟩, step384310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313746 : Forces 13 101 13 [1,4,0,9,0,0,7,3,11,12,6,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step220513 : Forces 13 101 12 [1,4,0,9,0,0,7,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step313742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313743⟩, True.intro⟩, step313744⟩, step313745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313747 : Forces 13 101 13 [1,4,0,9,0,0,7,3,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step313748 : Forces 13 101 13 [1,4,12,9,0,0,7,3,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step384312 : Forces 13 101 14 [1,4,0,9,12,0,7,3,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384313 : Forces 13 101 14 [1,4,13,9,12,0,7,3,0,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step422169 : Forces 13 101 15 [1,4,0,9,12,13,7,3,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422170 : Forces 13 101 15 [1,4,14,9,12,13,7,3,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step422171 : Forces 13 101 15 [1,4,0,9,12,13,7,3,14,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step384314 : Forces 13 101 14 [1,4,0,9,12,13,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step422169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384315 : Forces 13 101 14 [1,4,0,9,12,0,7,3,13,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step313749 : Forces 13 101 13 [1,4,0,9,12,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step384312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384313⟩, True.intro⟩, True.intro⟩, step384314⟩, True.intro⟩, True.intro⟩, step384315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313750 : Forces 13 101 13 [1,4,0,9,0,12,7,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step313751 : Forces 13 101 13 [1,4,0,9,0,0,7,3,12,11,6,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step220514 : Forces 13 101 12 [1,4,0,9,0,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step313747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313748⟩, True.intro⟩, step313749⟩, step313750⟩, True.intro⟩, True.intro⟩, step313751⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142391 : Forces 13 101 11 [1,4,0,9,0,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220510⟩, True.intro⟩, step220511⟩, step220512⟩, True.intro⟩, True.intro⟩, step220513⟩, step220514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81585 : Forces 13 101 10 [1,4,0,9,0,0,7,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step142391
  decide +kernel

theorem step220515 : Forces 13 101 12 [1,4,0,0,9,0,7,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step313752 : Forces 13 101 13 [1,4,11,0,9,0,7,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step384316 : Forces 13 101 14 [1,4,11,12,9,0,7,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step384317 : Forces 13 101 14 [1,4,11,12,9,13,7,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step384318 : Forces 13 101 14 [1,4,11,12,9,0,7,3,13,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step384319 : Forces 13 101 14 [1,4,11,12,9,0,7,3,0,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step313753 : Forces 13 101 13 [1,4,11,12,9,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384317⟩, True.intro⟩, True.intro⟩, step384318⟩, step384319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384320 : Forces 13 101 14 [1,4,11,0,9,12,7,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step384321 : Forces 13 101 14 [1,4,11,13,9,12,7,3,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step384322 : Forces 13 101 14 [1,4,11,0,9,12,7,3,13,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step384323 : Forces 13 101 14 [1,4,11,0,9,12,7,3,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step313754 : Forces 13 101 13 [1,4,11,0,9,12,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384322⟩, step384323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313755 : Forces 13 101 13 [1,4,11,0,9,0,7,3,12,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step384324 : Forces 13 101 14 [1,4,11,0,9,0,7,3,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step422172 : Forces 13 101 15 [1,4,11,13,9,0,7,3,0,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step422173 : Forces 13 101 15 [1,4,11,13,9,14,7,3,0,12,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step422174 : Forces 13 101 15 [1,4,11,13,9,0,7,3,14,12,6,2] [] Required := by
  refine collision 1 5 7 12 37 ?_
  decide +kernel

theorem step384325 : Forces 13 101 14 [1,4,11,13,9,0,7,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step422172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422173⟩, True.intro⟩, True.intro⟩, step422174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384326 : Forces 13 101 14 [1,4,11,0,9,13,7,3,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step384327 : Forces 13 101 14 [1,4,11,0,9,0,7,3,13,12,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step313756 : Forces 13 101 13 [1,4,11,0,9,0,7,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step384324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384325⟩, True.intro⟩, step384326⟩, True.intro⟩, True.intro⟩, step384327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220516 : Forces 13 101 12 [1,4,11,0,9,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step313753⟩, True.intro⟩, step313754⟩, True.intro⟩, True.intro⟩, step313755⟩, step313756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313757 : Forces 13 101 13 [1,4,0,11,9,0,7,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384328 : Forces 13 101 14 [1,4,12,11,9,0,7,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step384329 : Forces 13 101 14 [1,4,12,11,9,13,7,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step384330 : Forces 13 101 14 [1,4,12,11,9,0,7,3,13,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step422175 : Forces 13 101 15 [1,4,12,11,9,0,7,3,0,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step422176 : Forces 13 101 15 [1,4,12,11,9,14,7,3,0,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step422177 : Forces 13 101 15 [1,4,12,11,9,0,7,3,14,13,6,2] [] Required := by
  refine collision 1 4 8 10 27 ?_
  decide +kernel

theorem step384331 : Forces 13 101 14 [1,4,12,11,9,0,7,3,0,13,6,2] [] Required := by
  refine splitGap ?_ step422175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422176⟩, True.intro⟩, True.intro⟩, step422177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313758 : Forces 13 101 13 [1,4,12,11,9,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384329⟩, True.intro⟩, True.intro⟩, step384330⟩, step384331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384332 : Forces 13 101 14 [1,4,0,11,9,12,7,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step384333 : Forces 13 101 14 [1,4,13,11,9,12,7,3,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step422178 : Forces 13 101 15 [1,4,0,11,9,12,7,3,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422179 : Forces 13 101 15 [1,4,14,11,9,12,7,3,13,0,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step422180 : Forces 13 101 15 [1,4,0,11,9,12,7,3,13,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step384334 : Forces 13 101 14 [1,4,0,11,9,12,7,3,13,0,6,2] [] Required := by
  refine splitGap ?_ step422178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384335 : Forces 13 101 14 [1,4,0,11,9,12,7,3,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step313759 : Forces 13 101 13 [1,4,0,11,9,12,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384334⟩, step384335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384336 : Forces 13 101 14 [1,4,0,11,9,0,7,3,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step422181 : Forces 13 101 15 [1,4,13,11,9,0,7,3,12,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step422182 : Forces 13 101 15 [1,4,13,11,9,14,7,3,12,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step422183 : Forces 13 101 15 [1,4,13,11,9,0,7,3,12,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384337 : Forces 13 101 14 [1,4,13,11,9,0,7,3,12,0,6,2] [] Required := by
  refine splitGap ?_ step422181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384338 : Forces 13 101 14 [1,4,0,11,9,13,7,3,12,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step384339 : Forces 13 101 14 [1,4,0,11,9,0,7,3,12,13,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step313760 : Forces 13 101 13 [1,4,0,11,9,0,7,3,12,0,6,2] [] Required := by
  refine splitGap ?_ step384336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384337⟩, True.intro⟩, True.intro⟩, step384338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313761 : Forces 13 101 13 [1,4,0,11,9,0,7,3,0,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step220517 : Forces 13 101 12 [1,4,0,11,9,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313758⟩, True.intro⟩, True.intro⟩, step313759⟩, True.intro⟩, True.intro⟩, step313760⟩, step313761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313762 : Forces 13 101 13 [1,4,0,0,9,11,7,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step384340 : Forces 13 101 14 [1,4,12,0,9,11,7,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step384341 : Forces 13 101 14 [1,4,12,13,9,11,7,3,0,0,6,2] [] Required := by
  refine collision 0 4 4 8 30 ?_
  decide +kernel

theorem step384342 : Forces 13 101 14 [1,4,12,0,9,11,7,3,13,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step384343 : Forces 13 101 14 [1,4,12,0,9,11,7,3,0,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step313763 : Forces 13 101 13 [1,4,12,0,9,11,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384342⟩, step384343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313764 : Forces 13 101 13 [1,4,0,12,9,11,7,3,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step384344 : Forces 13 101 14 [1,4,0,0,9,11,7,3,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step384345 : Forces 13 101 14 [1,4,13,0,9,11,7,3,12,0,6,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step384346 : Forces 13 101 14 [1,4,0,13,9,11,7,3,12,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step384347 : Forces 13 101 14 [1,4,0,0,9,11,7,3,12,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step313765 : Forces 13 101 13 [1,4,0,0,9,11,7,3,12,0,6,2] [] Required := by
  refine splitGap ?_ step384344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384345⟩, step384346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313766 : Forces 13 101 13 [1,4,0,0,9,11,7,3,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step220518 : Forces 13 101 12 [1,4,0,0,9,11,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313763⟩, step313764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313765⟩, step313766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313767 : Forces 13 101 13 [1,4,0,0,9,0,7,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step313768 : Forces 13 101 13 [1,4,12,0,9,0,7,3,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step313769 : Forces 13 101 13 [1,4,0,12,9,0,7,3,11,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step313770 : Forces 13 101 13 [1,4,0,0,9,12,7,3,11,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step313771 : Forces 13 101 13 [1,4,0,0,9,0,7,3,11,12,6,2] [] Required := by
  refine priced 5002 [(469,p 0x990628f2c518828c2),(156,p 0x88e628b1c318818c2)] ?_
  decide +kernel

theorem step220519 : Forces 13 101 12 [1,4,0,0,9,0,7,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step313767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313768⟩, step313769⟩, True.intro⟩, step313770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313772 : Forces 13 101 13 [1,4,0,0,9,0,7,3,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step313773 : Forces 13 101 13 [1,4,12,0,9,0,7,3,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step384348 : Forces 13 101 14 [1,4,0,12,9,0,7,3,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384349 : Forces 13 101 14 [1,4,13,12,9,0,7,3,0,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step422184 : Forces 13 101 15 [1,4,0,12,9,13,7,3,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422185 : Forces 13 101 15 [1,4,14,12,9,13,7,3,0,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step422186 : Forces 13 101 15 [1,4,0,12,9,13,7,3,14,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step384350 : Forces 13 101 14 [1,4,0,12,9,13,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step422184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384351 : Forces 13 101 14 [1,4,0,12,9,0,7,3,13,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step313774 : Forces 13 101 13 [1,4,0,12,9,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step384348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384349⟩, True.intro⟩, True.intro⟩, step384350⟩, True.intro⟩, True.intro⟩, step384351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313775 : Forces 13 101 13 [1,4,0,0,9,12,7,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step313776 : Forces 13 101 13 [1,4,0,0,9,0,7,3,12,11,6,2] [] Required := by
  refine priced 5002 [(469,p 0x990628f2c518828c2),(156,p 0x88e628b1c318818c2)] ?_
  decide +kernel

theorem step220520 : Forces 13 101 12 [1,4,0,0,9,0,7,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step313772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313773⟩, step313774⟩, True.intro⟩, step313775⟩, True.intro⟩, True.intro⟩, step313776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142392 : Forces 13 101 11 [1,4,0,0,9,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220516⟩, step220517⟩, True.intro⟩, step220518⟩, True.intro⟩, True.intro⟩, step220519⟩, step220520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81586 : Forces 13 101 10 [1,4,0,0,9,0,7,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step142392
  decide +kernel

theorem step220521 : Forces 13 101 12 [1,4,0,0,0,9,7,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step220522 : Forces 13 101 12 [1,4,11,0,0,9,7,3,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step313777 : Forces 13 101 13 [1,4,0,11,0,9,7,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step313778 : Forces 13 101 13 [1,4,12,11,0,9,7,3,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step384352 : Forces 13 101 14 [1,4,0,11,12,9,7,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step384353 : Forces 13 101 14 [1,4,13,11,12,9,7,3,0,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step384354 : Forces 13 101 14 [1,4,0,11,12,9,7,3,13,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step384355 : Forces 13 101 14 [1,4,0,11,12,9,7,3,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step313779 : Forces 13 101 13 [1,4,0,11,12,9,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384354⟩, step384355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384356 : Forces 13 101 14 [1,4,0,11,0,9,7,3,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step384357 : Forces 13 101 14 [1,4,13,11,0,9,7,3,12,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa528294a)] ?_
  decide +kernel

theorem step384358 : Forces 13 101 14 [1,4,0,11,13,9,7,3,12,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step384359 : Forces 13 101 14 [1,4,0,11,0,9,7,3,12,13,6,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step313780 : Forces 13 101 13 [1,4,0,11,0,9,7,3,12,0,6,2] [] Required := by
  refine splitGap ?_ step384356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384357⟩, True.intro⟩, step384358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384360 : Forces 13 101 14 [1,4,0,11,0,9,7,3,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384361 : Forces 13 101 14 [1,4,13,11,0,9,7,3,0,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step422187 : Forces 13 101 15 [1,4,0,11,13,9,7,3,0,12,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422188 : Forces 13 101 15 [1,4,14,11,13,9,7,3,0,12,6,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step422189 : Forces 13 101 15 [1,4,0,11,13,9,7,3,14,12,6,2] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step384362 : Forces 13 101 14 [1,4,0,11,13,9,7,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step422187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384363 : Forces 13 101 14 [1,4,0,11,0,9,7,3,13,12,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step313781 : Forces 13 101 13 [1,4,0,11,0,9,7,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step384360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384361⟩, True.intro⟩, step384362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220523 : Forces 13 101 12 [1,4,0,11,0,9,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313778⟩, True.intro⟩, step313779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313780⟩, step313781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313782 : Forces 13 101 13 [1,4,0,0,11,9,7,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step313783 : Forces 13 101 13 [1,4,12,0,11,9,7,3,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step384364 : Forces 13 101 14 [1,4,0,12,11,9,7,3,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step384365 : Forces 13 101 14 [1,4,13,12,11,9,7,3,0,0,6,2] [] Required := by
  refine collision 0 4 4 8 30 ?_
  decide +kernel

theorem step384366 : Forces 13 101 14 [1,4,0,12,11,9,7,3,13,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step384367 : Forces 13 101 14 [1,4,0,12,11,9,7,3,0,13,6,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step313784 : Forces 13 101 13 [1,4,0,12,11,9,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step384364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384366⟩, step384367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384368 : Forces 13 101 14 [1,4,0,0,11,9,7,3,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step384369 : Forces 13 101 14 [1,4,13,0,11,9,7,3,12,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xc5282908),(1,p 0xa5282908)] ?_
  decide +kernel

theorem step422190 : Forces 13 101 15 [1,4,0,13,11,9,7,3,12,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422191 : Forces 13 101 15 [1,4,14,13,11,9,7,3,12,0,6,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step422192 : Forces 13 101 15 [1,4,0,13,11,9,7,3,12,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step384370 : Forces 13 101 14 [1,4,0,13,11,9,7,3,12,0,6,2] [] Required := by
  refine splitGap ?_ step422190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384371 : Forces 13 101 14 [1,4,0,0,11,9,7,3,12,13,6,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step313785 : Forces 13 101 13 [1,4,0,0,11,9,7,3,12,0,6,2] [] Required := by
  refine splitGap ?_ step384368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384369⟩, step384370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313786 : Forces 13 101 13 [1,4,0,0,11,9,7,3,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step220524 : Forces 13 101 12 [1,4,0,0,11,9,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step313782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313783⟩, step313784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313785⟩, step313786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313787 : Forces 13 101 13 [1,4,0,0,0,9,7,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step313788 : Forces 13 101 13 [1,4,12,0,0,9,7,3,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step384372 : Forces 13 101 14 [1,4,0,12,0,9,7,3,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step384373 : Forces 13 101 14 [1,4,13,12,0,9,7,3,11,0,6,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step440219 : Forces 13 101 16 [1,4,0,12,13,9,7,3,11,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step440220 : Forces 13 101 16 [1,4,15,12,13,9,7,3,11,0,6,2] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step440221 : Forces 13 101 16 [1,4,0,12,13,9,7,3,11,15,6,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step422193 : Forces 13 101 15 [1,4,0,12,13,9,7,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step440219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384374 : Forces 13 101 14 [1,4,0,12,13,9,7,3,11,0,6,2] [] Required := by
  refine advance 7 9 ?_ step422193
  decide +kernel

theorem step384375 : Forces 13 101 14 [1,4,0,12,0,9,7,3,11,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step313789 : Forces 13 101 13 [1,4,0,12,0,9,7,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step384372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384373⟩, True.intro⟩, step384374⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313790 : Forces 13 101 13 [1,4,0,0,12,9,7,3,11,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step313791 : Forces 13 101 13 [1,4,0,0,0,9,7,3,11,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step220525 : Forces 13 101 12 [1,4,0,0,0,9,7,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step313787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313788⟩, step313789⟩, step313790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220526 : Forces 13 101 12 [1,4,0,0,0,9,7,3,0,11,6,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step142393 : Forces 13 101 11 [1,4,0,0,0,9,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step220521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220522⟩, step220523⟩, step220524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step220525⟩, step220526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81587 : Forces 13 101 10 [1,4,0,0,0,9,7,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step142393
  decide +kernel

theorem step81588 : Forces 13 101 10 [1,4,0,0,0,0,7,3,9,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x326292314814a39344d2c518828c2),(1,p 0x326292314814a39344d2c418820c2),(4,p 0x1a59218c6)] ?_
  decide +kernel

theorem step220527 : Forces 13 101 12 [1,4,0,0,0,0,7,3,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step220528 : Forces 13 101 12 [1,4,11,0,0,0,7,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step313792 : Forces 13 101 13 [1,4,0,11,0,0,7,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step313793 : Forces 13 101 13 [1,4,12,11,0,0,7,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step384376 : Forces 13 101 14 [1,4,0,11,12,0,7,3,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384377 : Forces 13 101 14 [1,4,13,11,12,0,7,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step384378 : Forces 13 101 14 [1,4,0,11,12,13,7,3,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step384379 : Forces 13 101 14 [1,4,0,11,12,0,7,3,13,9,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step313794 : Forces 13 101 13 [1,4,0,11,12,0,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step384376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384377⟩, True.intro⟩, True.intro⟩, step384378⟩, True.intro⟩, True.intro⟩, step384379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384380 : Forces 13 101 14 [1,4,0,11,0,12,7,3,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384381 : Forces 13 101 14 [1,4,13,11,0,12,7,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step422194 : Forces 13 101 15 [1,4,0,11,13,12,7,3,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422195 : Forces 13 101 15 [1,4,14,11,13,12,7,3,0,9,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step422196 : Forces 13 101 15 [1,4,0,11,13,12,7,3,14,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step384382 : Forces 13 101 14 [1,4,0,11,13,12,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step422194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384383 : Forces 13 101 14 [1,4,0,11,0,12,7,3,13,9,6,2] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step313795 : Forces 13 101 13 [1,4,0,11,0,12,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step384380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384381⟩, True.intro⟩, step384382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313796 : Forces 13 101 13 [1,4,0,11,0,0,7,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220529 : Forces 13 101 12 [1,4,0,11,0,0,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step313792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313793⟩, True.intro⟩, step313794⟩, step313795⟩, True.intro⟩, True.intro⟩, step313796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313797 : Forces 13 101 13 [1,4,0,0,11,0,7,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step313798 : Forces 13 101 13 [1,4,12,0,11,0,7,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step384384 : Forces 13 101 14 [1,4,0,12,11,0,7,3,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384385 : Forces 13 101 14 [1,4,13,12,11,0,7,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step384386 : Forces 13 101 14 [1,4,0,12,11,13,7,3,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step384387 : Forces 13 101 14 [1,4,0,12,11,0,7,3,13,9,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step313799 : Forces 13 101 13 [1,4,0,12,11,0,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step384384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384385⟩, True.intro⟩, True.intro⟩, step384386⟩, True.intro⟩, True.intro⟩, step384387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384388 : Forces 13 101 14 [1,4,0,0,11,12,7,3,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step384389 : Forces 13 101 14 [1,4,13,0,11,12,7,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step422197 : Forces 13 101 15 [1,4,0,13,11,12,7,3,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422198 : Forces 13 101 15 [1,4,14,13,11,12,7,3,0,9,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step422199 : Forces 13 101 15 [1,4,0,13,11,12,7,3,14,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step384390 : Forces 13 101 14 [1,4,0,13,11,12,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step422197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384391 : Forces 13 101 14 [1,4,0,0,11,12,7,3,13,9,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step313800 : Forces 13 101 13 [1,4,0,0,11,12,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step384388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384389⟩, step384390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313801 : Forces 13 101 13 [1,4,0,0,11,0,7,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220530 : Forces 13 101 12 [1,4,0,0,11,0,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step313797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313798⟩, step313799⟩, True.intro⟩, step313800⟩, True.intro⟩, True.intro⟩, step313801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313802 : Forces 13 101 13 [1,4,0,0,0,11,7,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step313803 : Forces 13 101 13 [1,4,12,0,0,11,7,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step384392 : Forces 13 101 14 [1,4,0,12,0,11,7,3,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384393 : Forces 13 101 14 [1,4,13,12,0,11,7,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step422200 : Forces 13 101 15 [1,4,0,12,13,11,7,3,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422201 : Forces 13 101 15 [1,4,14,12,13,11,7,3,0,9,6,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step422202 : Forces 13 101 15 [1,4,0,12,13,11,7,3,14,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step384394 : Forces 13 101 14 [1,4,0,12,13,11,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step422200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384395 : Forces 13 101 14 [1,4,0,12,0,11,7,3,13,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step313804 : Forces 13 101 13 [1,4,0,12,0,11,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step384392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384393⟩, True.intro⟩, step384394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384396 : Forces 13 101 14 [1,4,0,0,12,11,7,3,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step384397 : Forces 13 101 14 [1,4,13,0,12,11,7,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step422203 : Forces 13 101 15 [1,4,0,13,12,11,7,3,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step422204 : Forces 13 101 15 [1,4,14,13,12,11,7,3,0,9,6,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step422205 : Forces 13 101 15 [1,4,0,13,12,11,7,3,14,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step384398 : Forces 13 101 14 [1,4,0,13,12,11,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step422203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384399 : Forces 13 101 14 [1,4,0,0,12,11,7,3,13,9,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step313805 : Forces 13 101 13 [1,4,0,0,12,11,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step384396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384397⟩, step384398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step313806 : Forces 13 101 13 [1,4,0,0,0,11,7,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step220531 : Forces 13 101 12 [1,4,0,0,0,11,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step313802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step313803⟩, step313804⟩, step313805⟩, True.intro⟩, True.intro⟩, True.intro⟩, step313806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step220532 : Forces 13 101 12 [1,4,0,0,0,0,7,3,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step142394 : Forces 13 101 11 [1,4,0,0,0,0,7,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step220527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step220528⟩, step220529⟩, step220530⟩, step220531⟩, True.intro⟩, True.intro⟩, step220532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81589 : Forces 13 101 10 [1,4,0,0,0,0,7,3,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step142394
  decide +kernel

theorem step38950 : Forces 13 101 9 [1,4,0,0,0,0,7,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step81583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81584⟩, step81585⟩, step81586⟩, step81587⟩, True.intro⟩, True.intro⟩, step81588⟩, step81589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17463 : Forces 13 101 8 [1,4,0,0,0,0,7,3,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step38950
  decide +kernel

end Pure13L101
