import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step178773 : Forces 13 101 12 [1,4,0,7,0,0,2,8,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step178774 : Forces 13 101 12 [1,4,11,7,0,0,2,8,0,0,6,3] [] Required := by
  refine priced 4 [(1,p 0x32a92940949c89a2948)] ?_
  decide +kernel

theorem step266729 : Forces 13 101 13 [1,4,0,7,11,0,2,8,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step266730 : Forces 13 101 13 [1,4,12,7,11,0,2,8,0,0,6,3] [] Required := by
  refine priced 10001 [(1429,p 0xcaa4a50252722398a),(1428,p 0x32992940949c398c)] ?_
  decide +kernel

theorem step356448 : Forces 13 101 14 [1,4,0,7,11,12,2,8,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step356449 : Forces 13 101 14 [1,4,13,7,11,12,2,8,0,0,6,3] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step356450 : Forces 13 101 14 [1,4,0,7,11,12,2,8,13,0,6,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step356451 : Forces 13 101 14 [1,4,0,7,11,12,2,8,0,13,6,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step266731 : Forces 13 101 13 [1,4,0,7,11,12,2,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step356448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356450⟩, step356451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356452 : Forces 13 101 14 [1,4,0,7,11,0,2,8,12,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step356453 : Forces 13 101 14 [1,4,13,7,11,0,2,8,12,0,6,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step407595 : Forces 13 101 15 [1,4,0,7,11,13,2,8,12,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step407596 : Forces 13 101 15 [1,4,14,7,11,13,2,8,12,0,6,3] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step407597 : Forces 13 101 15 [1,4,0,7,11,13,2,8,12,14,6,3] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step356454 : Forces 13 101 14 [1,4,0,7,11,13,2,8,12,0,6,3] [] Required := by
  refine splitGap ?_ step407595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356455 : Forces 13 101 14 [1,4,0,7,11,0,2,8,12,13,6,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step266732 : Forces 13 101 13 [1,4,0,7,11,0,2,8,12,0,6,3] [] Required := by
  refine splitGap ?_ step356452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356453⟩, True.intro⟩, True.intro⟩, step356454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266733 : Forces 13 101 13 [1,4,0,7,11,0,2,8,0,12,6,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step178775 : Forces 13 101 12 [1,4,0,7,11,0,2,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step266729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266730⟩, True.intro⟩, True.intro⟩, step266731⟩, True.intro⟩, True.intro⟩, step266732⟩, step266733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266734 : Forces 13 101 13 [1,4,0,7,0,11,2,8,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step266735 : Forces 13 101 13 [1,4,12,7,0,11,2,8,0,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xcaa4a5025271e2948),(1,p 0xca64a5025271e2948),(1,p 0xca64a502527162948)] ?_
  decide +kernel

theorem step407598 : Forces 13 101 15 [1,4,0,7,12,11,2,8,0,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step407599 : Forces 13 101 15 [1,4,14,7,12,11,2,8,0,0,6,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step433662 : Forces 13 101 16 [1,4,0,7,12,11,2,8,14,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433663 : Forces 13 101 16 [1,4,15,7,12,11,2,8,14,0,6,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step433664 : Forces 13 101 16 [1,4,0,7,12,11,2,8,14,15,6,3] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step407600 : Forces 13 101 15 [1,4,0,7,12,11,2,8,14,0,6,3] [] Required := by
  refine splitGap ?_ step433662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407601 : Forces 13 101 15 [1,4,0,7,12,11,2,8,0,14,6,3] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step356456 : Forces 13 101 14 [1,4,0,7,12,11,2,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step407598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407600⟩, step407601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266736 : Forces 13 101 13 [1,4,0,7,12,11,2,8,0,0,6,3] [] Required := by
  refine advance 5 7 ?_ step356456
  decide +kernel

theorem step407602 : Forces 13 101 15 [1,4,0,7,0,11,2,8,12,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407603 : Forces 13 101 15 [1,4,14,7,0,11,2,8,12,0,6,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step407604 : Forces 13 101 15 [1,4,0,7,14,11,2,8,12,0,6,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step407605 : Forces 13 101 15 [1,4,0,7,0,11,2,8,12,14,6,3] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step356457 : Forces 13 101 14 [1,4,0,7,0,11,2,8,12,0,6,3] [] Required := by
  refine splitGap ?_ step407602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407603⟩, True.intro⟩, step407604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266737 : Forces 13 101 13 [1,4,0,7,0,11,2,8,12,0,6,3] [] Required := by
  refine advance 5 7 ?_ step356457
  decide +kernel

theorem step266738 : Forces 13 101 13 [1,4,0,7,0,11,2,8,0,12,6,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step178776 : Forces 13 101 12 [1,4,0,7,0,11,2,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step266734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266735⟩, True.intro⟩, step266736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266737⟩, step266738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266739 : Forces 13 101 13 [1,4,0,7,0,0,2,8,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step266740 : Forces 13 101 13 [1,4,12,7,0,0,2,8,11,0,6,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step266741 : Forces 13 101 13 [1,4,0,7,12,0,2,8,11,0,6,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step356458 : Forces 13 101 14 [1,4,0,7,0,12,2,8,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step356459 : Forces 13 101 14 [1,4,13,7,0,12,2,8,11,0,6,3] [] Required := by
  refine priced 4 [(1,p 0x1929491e2948)] ?_
  decide +kernel

theorem step433665 : Forces 13 101 16 [1,4,0,7,13,12,2,8,11,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433666 : Forces 13 101 16 [1,4,15,7,13,12,2,8,11,0,6,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step433667 : Forces 13 101 16 [1,4,0,7,13,12,2,8,11,15,6,3] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step407606 : Forces 13 101 15 [1,4,0,7,13,12,2,8,11,0,6,3] [] Required := by
  refine splitGap ?_ step433665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356460 : Forces 13 101 14 [1,4,0,7,13,12,2,8,11,0,6,3] [] Required := by
  refine advance 5 7 ?_ step407606
  decide +kernel

theorem step356461 : Forces 13 101 14 [1,4,0,7,0,12,2,8,11,13,6,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step266742 : Forces 13 101 13 [1,4,0,7,0,12,2,8,11,0,6,3] [] Required := by
  refine splitGap ?_ step356458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356459⟩, True.intro⟩, step356460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266743 : Forces 13 101 13 [1,4,0,7,0,0,2,8,11,12,6,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step178777 : Forces 13 101 12 [1,4,0,7,0,0,2,8,11,0,6,3] [] Required := by
  refine splitGap ?_ step266739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266740⟩, True.intro⟩, step266741⟩, step266742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266744 : Forces 13 101 13 [1,4,0,7,0,0,2,8,0,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step266745 : Forces 13 101 13 [1,4,12,7,0,0,2,8,0,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step356462 : Forces 13 101 14 [1,4,0,7,12,0,2,8,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356463 : Forces 13 101 14 [1,4,13,7,12,0,2,8,0,11,6,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step407607 : Forces 13 101 15 [1,4,0,7,12,13,2,8,0,11,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step407608 : Forces 13 101 15 [1,4,14,7,12,13,2,8,0,11,6,3] [] Required := by
  refine collision 1 4 4 6 25 ?_
  decide +kernel

theorem step407609 : Forces 13 101 15 [1,4,0,7,12,13,2,8,14,11,6,3] [] Required := by
  refine collision 3 7 8 12 34 ?_
  decide +kernel

theorem step356464 : Forces 13 101 14 [1,4,0,7,12,13,2,8,0,11,6,3] [] Required := by
  refine splitGap ?_ step407607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356465 : Forces 13 101 14 [1,4,0,7,12,0,2,8,13,11,6,3] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step266746 : Forces 13 101 13 [1,4,0,7,12,0,2,8,0,11,6,3] [] Required := by
  refine splitGap ?_ step356462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356463⟩, True.intro⟩, True.intro⟩, step356464⟩, True.intro⟩, True.intro⟩, step356465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356466 : Forces 13 101 14 [1,4,0,7,0,12,2,8,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step356467 : Forces 13 101 14 [1,4,13,7,0,12,2,8,0,11,6,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step356468 : Forces 13 101 14 [1,4,0,7,13,12,2,8,0,11,6,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step433668 : Forces 13 101 16 [1,4,0,7,0,12,2,8,13,11,6,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433669 : Forces 13 101 16 [1,4,15,7,0,12,2,8,13,11,6,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step433670 : Forces 13 101 16 [1,4,0,7,15,12,2,8,13,11,6,3] [] Required := by
  refine collision 3 6 6 10 34 ?_
  decide +kernel

theorem step407610 : Forces 13 101 15 [1,4,0,7,0,12,2,8,13,11,6,3] [] Required := by
  refine splitGap ?_ step433668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433669⟩, True.intro⟩, step433670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356469 : Forces 13 101 14 [1,4,0,7,0,12,2,8,13,11,6,3] [] Required := by
  refine advance 5 7 ?_ step407610
  decide +kernel

theorem step266747 : Forces 13 101 13 [1,4,0,7,0,12,2,8,0,11,6,3] [] Required := by
  refine splitGap ?_ step356466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356467⟩, True.intro⟩, step356468⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266748 : Forces 13 101 13 [1,4,0,7,0,0,2,8,12,11,6,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step178778 : Forces 13 101 12 [1,4,0,7,0,0,2,8,0,11,6,3] [] Required := by
  refine splitGap ?_ step266744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266745⟩, True.intro⟩, step266746⟩, step266747⟩, True.intro⟩, True.intro⟩, step266748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111429 : Forces 13 101 11 [1,4,0,7,0,0,2,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step178773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178774⟩, True.intro⟩, step178775⟩, step178776⟩, True.intro⟩, True.intro⟩, step178777⟩, step178778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59038 : Forces 13 101 10 [1,4,0,7,0,0,2,8,0,0,6,3] [] Required := by
  refine advance 6 8 ?_ step111429
  decide +kernel

theorem step27292 : Forces 13 101 9 [1,4,0,7,0,0,2,8,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59038
  decide +kernel

theorem step111430 : Forces 13 101 11 [1,4,0,7,0,0,2,0,8,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step111431 : Forces 13 101 11 [1,4,10,7,0,0,2,0,8,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x64b52499283913c52902946)] ?_
  decide +kernel

theorem step178779 : Forces 13 101 12 [1,4,0,7,10,0,2,0,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178780 : Forces 13 101 12 [1,4,11,7,10,0,2,0,8,0,6,3] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step266749 : Forces 13 101 13 [1,4,0,7,10,11,2,0,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step266750 : Forces 13 101 13 [1,4,12,7,10,11,2,0,8,0,6,3] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step266751 : Forces 13 101 13 [1,4,0,7,10,11,2,12,8,0,6,3] [] Required := by
  refine priced 9999 [(385,p 0x19314918a40c51c5a8c3c718838c2),(384,p 0xc98a48c520628e3c518828c2)] ?_
  decide +kernel

theorem step266752 : Forces 13 101 13 [1,4,0,7,10,11,2,0,8,12,6,3] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step178781 : Forces 13 101 12 [1,4,0,7,10,11,2,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step266749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266751⟩, True.intro⟩, step266752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266753 : Forces 13 101 13 [1,4,0,7,10,0,2,11,8,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step266754 : Forces 13 101 13 [1,4,12,7,10,0,2,11,8,0,6,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step266755 : Forces 13 101 13 [1,4,0,7,10,12,2,11,8,0,6,3] [] Required := by
  refine priced 9999 [(385,p 0x19314918a40c51c5a8c3c718838c2),(384,p 0xc98a48c520628e3c518828c2)] ?_
  decide +kernel

theorem step266756 : Forces 13 101 13 [1,4,0,7,10,0,2,11,8,12,6,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step178782 : Forces 13 101 12 [1,4,0,7,10,0,2,11,8,0,6,3] [] Required := by
  refine splitGap ?_ step266753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266754⟩, True.intro⟩, True.intro⟩, step266755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178783 : Forces 13 101 12 [1,4,0,7,10,0,2,0,8,11,6,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step111432 : Forces 13 101 11 [1,4,0,7,10,0,2,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step178779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178780⟩, True.intro⟩, True.intro⟩, step178781⟩, True.intro⟩, step178782⟩, True.intro⟩, step178783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178784 : Forces 13 101 12 [1,4,0,7,0,10,2,0,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step178785 : Forces 13 101 12 [1,4,11,7,0,10,2,0,8,0,6,3] [] Required := by
  refine priced 10000 [(333,p 0x3262924c941c420c3c72902946),(667,p 0x193149264a0e21061e3148),(333,p 0x192949264a0e21061e3148),(667,p 0x192949264a0e21061e2948)] ?_
  decide +kernel

theorem step356470 : Forces 13 101 14 [1,4,0,7,11,10,2,0,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step356471 : Forces 13 101 14 [1,4,13,7,11,10,2,0,8,0,6,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step356472 : Forces 13 101 14 [1,4,0,7,11,10,2,13,8,0,6,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step356473 : Forces 13 101 14 [1,4,0,7,11,10,2,0,8,13,6,3] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step266757 : Forces 13 101 13 [1,4,0,7,11,10,2,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step356470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356472⟩, True.intro⟩, step356473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178786 : Forces 13 101 12 [1,4,0,7,11,10,2,0,8,0,6,3] [] Required := by
  refine advance 5 7 ?_ step266757
  decide +kernel

theorem step407611 : Forces 13 101 15 [1,4,0,7,0,10,2,11,8,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407612 : Forces 13 101 15 [1,4,14,7,0,10,2,11,8,0,6,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step407613 : Forces 13 101 15 [1,4,0,7,14,10,2,11,8,0,6,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step407614 : Forces 13 101 15 [1,4,0,7,0,10,2,11,8,14,6,3] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step356474 : Forces 13 101 14 [1,4,0,7,0,10,2,11,8,0,6,3] [] Required := by
  refine splitGap ?_ step407611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407612⟩, True.intro⟩, step407613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266758 : Forces 13 101 13 [1,4,0,7,0,10,2,11,8,0,6,3] [] Required := by
  refine advance 6 8 ?_ step356474
  decide +kernel

theorem step178787 : Forces 13 101 12 [1,4,0,7,0,10,2,11,8,0,6,3] [] Required := by
  refine advance 5 7 ?_ step266758
  decide +kernel

theorem step356475 : Forces 13 101 14 [1,4,0,7,0,10,2,0,8,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step356476 : Forces 13 101 14 [1,4,13,7,0,10,2,0,8,11,6,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step356477 : Forces 13 101 14 [1,4,0,7,13,10,2,0,8,11,6,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step356478 : Forces 13 101 14 [1,4,0,7,0,10,2,13,8,11,6,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step266759 : Forces 13 101 13 [1,4,0,7,0,10,2,0,8,11,6,3] [] Required := by
  refine splitGap ?_ step356475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356476⟩, True.intro⟩, step356477⟩, True.intro⟩, True.intro⟩, step356478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178788 : Forces 13 101 12 [1,4,0,7,0,10,2,0,8,11,6,3] [] Required := by
  refine advance 5 7 ?_ step266759
  decide +kernel

theorem step111433 : Forces 13 101 11 [1,4,0,7,0,10,2,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step178784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178785⟩, True.intro⟩, step178786⟩, True.intro⟩, True.intro⟩, step178787⟩, True.intro⟩, step178788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178789 : Forces 13 101 12 [1,4,0,7,0,0,2,10,8,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step178790 : Forces 13 101 12 [1,4,11,7,0,0,2,10,8,0,6,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step178791 : Forces 13 101 12 [1,4,0,7,11,0,2,10,8,0,6,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step407615 : Forces 13 101 15 [1,4,0,7,0,11,2,10,8,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step407616 : Forces 13 101 15 [1,4,14,7,0,11,2,10,8,0,6,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step433671 : Forces 13 101 16 [1,4,0,7,14,11,2,10,8,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step433672 : Forces 13 101 16 [1,4,15,7,14,11,2,10,8,0,6,3] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step433673 : Forces 13 101 16 [1,4,0,7,14,11,2,10,8,15,6,3] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step407617 : Forces 13 101 15 [1,4,0,7,14,11,2,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step433671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407618 : Forces 13 101 15 [1,4,0,7,0,11,2,10,8,14,6,3] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step356479 : Forces 13 101 14 [1,4,0,7,0,11,2,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step407615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407616⟩, True.intro⟩, step407617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266760 : Forces 13 101 13 [1,4,0,7,0,11,2,10,8,0,6,3] [] Required := by
  refine advance 5 7 ?_ step356479
  decide +kernel

theorem step178792 : Forces 13 101 12 [1,4,0,7,0,11,2,10,8,0,6,3] [] Required := by
  refine advance 6 8 ?_ step266760
  decide +kernel

theorem step178793 : Forces 13 101 12 [1,4,0,7,0,0,2,10,8,11,6,3] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step111434 : Forces 13 101 11 [1,4,0,7,0,0,2,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step178789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178790⟩, True.intro⟩, step178791⟩, step178792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178794 : Forces 13 101 12 [1,4,0,7,0,0,2,0,8,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step178795 : Forces 13 101 12 [1,4,11,7,0,0,2,0,8,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step178796 : Forces 13 101 12 [1,4,0,7,11,0,2,0,8,10,6,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step266761 : Forces 13 101 13 [1,4,0,7,0,11,2,0,8,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step266762 : Forces 13 101 13 [1,4,12,7,0,11,2,0,8,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step266763 : Forces 13 101 13 [1,4,0,7,12,11,2,0,8,10,6,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step266764 : Forces 13 101 13 [1,4,0,7,0,11,2,12,8,10,6,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step178797 : Forces 13 101 12 [1,4,0,7,0,11,2,0,8,10,6,3] [] Required := by
  refine splitGap ?_ step266761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266762⟩, True.intro⟩, step266763⟩, True.intro⟩, True.intro⟩, step266764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178798 : Forces 13 101 12 [1,4,0,7,0,0,2,11,8,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step111435 : Forces 13 101 11 [1,4,0,7,0,0,2,0,8,10,6,3] [] Required := by
  refine splitGap ?_ step178794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178795⟩, True.intro⟩, step178796⟩, step178797⟩, True.intro⟩, step178798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59039 : Forces 13 101 10 [1,4,0,7,0,0,2,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step111430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111431⟩, True.intro⟩, step111432⟩, step111433⟩, True.intro⟩, step111434⟩, True.intro⟩, step111435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27293 : Forces 13 101 9 [1,4,0,7,0,0,2,0,8,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59039
  decide +kernel

theorem step111436 : Forces 13 101 11 [1,4,0,7,0,0,2,0,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step111437 : Forces 13 101 11 [1,4,10,7,0,0,2,0,0,8,6,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step111438 : Forces 13 101 11 [1,4,0,7,10,0,2,0,0,8,6,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step178799 : Forces 13 101 12 [1,4,0,7,0,10,2,0,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step178800 : Forces 13 101 12 [1,4,11,7,0,10,2,0,0,8,6,3] [] Required := by
  refine priced 10000 [(333,p 0x194c941c420c3c72902946),(667,p 0xca64a0e21061e3148),(333,p 0xaa64a0e21061e3148),(667,p 0xaa64a0e21061e2948)] ?_
  decide +kernel

theorem step356480 : Forces 13 101 14 [1,4,0,7,11,10,2,0,0,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step356481 : Forces 13 101 14 [1,4,13,7,11,10,2,0,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step445006 : Forces 13 101 17 [1,4,0,7,11,10,2,13,0,8,6,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445007 : Forces 13 101 17 [1,4,16,7,11,10,2,13,0,8,6,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step445008 : Forces 13 101 17 [1,4,0,7,11,10,2,13,16,8,6,3] [] Required := by
  refine collision 3 7 8 11 30 ?_
  decide +kernel

theorem step433674 : Forces 13 101 16 [1,4,0,7,11,10,2,13,0,8,6,3] [] Required := by
  refine splitGap ?_ step445006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407619 : Forces 13 101 15 [1,4,0,7,11,10,2,13,0,8,6,3] [] Required := by
  refine advance 6 8 ?_ step433674
  decide +kernel

theorem step356482 : Forces 13 101 14 [1,4,0,7,11,10,2,13,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step407619
  decide +kernel

theorem step356483 : Forces 13 101 14 [1,4,0,7,11,10,2,0,13,8,6,3] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step266765 : Forces 13 101 13 [1,4,0,7,11,10,2,0,0,8,6,3] [] Required := by
  refine splitGap ?_ step356480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356482⟩, step356483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178801 : Forces 13 101 12 [1,4,0,7,11,10,2,0,0,8,6,3] [] Required := by
  refine advance 5 7 ?_ step266765
  decide +kernel

theorem step178802 : Forces 13 101 12 [1,4,0,7,0,10,2,11,0,8,6,3] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step356484 : Forces 13 101 14 [1,4,0,7,0,10,2,0,11,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step356485 : Forces 13 101 14 [1,4,13,7,0,10,2,0,11,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step356486 : Forces 13 101 14 [1,4,0,7,13,10,2,0,11,8,6,3] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step356487 : Forces 13 101 14 [1,4,0,7,0,10,2,13,11,8,6,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step266766 : Forces 13 101 13 [1,4,0,7,0,10,2,0,11,8,6,3] [] Required := by
  refine splitGap ?_ step356484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356485⟩, True.intro⟩, step356486⟩, True.intro⟩, True.intro⟩, step356487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178803 : Forces 13 101 12 [1,4,0,7,0,10,2,0,11,8,6,3] [] Required := by
  refine advance 5 7 ?_ step266766
  decide +kernel

theorem step111439 : Forces 13 101 11 [1,4,0,7,0,10,2,0,0,8,6,3] [] Required := by
  refine splitGap ?_ step178799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178800⟩, True.intro⟩, step178801⟩, True.intro⟩, True.intro⟩, step178802⟩, step178803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178804 : Forces 13 101 12 [1,4,0,7,0,0,2,10,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step178805 : Forces 13 101 12 [1,4,11,7,0,0,2,10,0,8,6,3] [] Required := by
  refine priced 4 [(1,p 0xa92940949c89a2948)] ?_
  decide +kernel

theorem step356488 : Forces 13 101 14 [1,4,0,7,11,0,2,10,0,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356489 : Forces 13 101 14 [1,4,13,7,11,0,2,10,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step445009 : Forces 13 101 17 [1,4,0,7,11,13,2,10,0,8,6,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450891 : Forces 13 101 20 [1,4,16,7,11,13,2,10,0,8,6,3] [19] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450892 : Forces 13 101 20 [1,4,16,7,11,13,2,10,19,8,6,3] [] Required := by
  refine collision 4 8 8 12 36 ?_
  decide +kernel

theorem step450525 : Forces 13 101 19 [1,4,16,7,11,13,2,10,0,8,6,3] [] Required := by
  refine splitGap ?_ step450891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449374 : Forces 13 101 18 [1,4,16,7,11,13,2,10,0,8,6,3] [] Required := by
  refine advance 3 5 ?_ step450525
  decide +kernel

theorem step445010 : Forces 13 101 17 [1,4,16,7,11,13,2,10,0,8,6,3] [] Required := by
  refine advance 9 12 ?_ step449374
  decide +kernel

theorem step445011 : Forces 13 101 17 [1,4,0,7,11,13,2,10,16,8,6,3] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step433675 : Forces 13 101 16 [1,4,0,7,11,13,2,10,0,8,6,3] [] Required := by
  refine splitGap ?_ step445009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407620 : Forces 13 101 15 [1,4,0,7,11,13,2,10,0,8,6,3] [] Required := by
  refine advance 5 7 ?_ step433675
  decide +kernel

theorem step356490 : Forces 13 101 14 [1,4,0,7,11,13,2,10,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step407620
  decide +kernel

theorem step356491 : Forces 13 101 14 [1,4,0,7,11,0,2,10,13,8,6,3] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step266767 : Forces 13 101 13 [1,4,0,7,11,0,2,10,0,8,6,3] [] Required := by
  refine splitGap ?_ step356488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356489⟩, True.intro⟩, True.intro⟩, step356490⟩, True.intro⟩, True.intro⟩, step356491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178806 : Forces 13 101 12 [1,4,0,7,11,0,2,10,0,8,6,3] [] Required := by
  refine advance 6 8 ?_ step266767
  decide +kernel

theorem step178807 : Forces 13 101 12 [1,4,0,7,0,11,2,10,0,8,6,3] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step178808 : Forces 13 101 12 [1,4,0,7,0,0,2,10,11,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111440 : Forces 13 101 11 [1,4,0,7,0,0,2,10,0,8,6,3] [] Required := by
  refine splitGap ?_ step178804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178805⟩, True.intro⟩, step178806⟩, step178807⟩, True.intro⟩, True.intro⟩, step178808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178809 : Forces 13 101 12 [1,4,0,7,0,0,2,0,10,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step178810 : Forces 13 101 12 [1,4,11,7,0,0,2,0,10,8,6,3] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step178811 : Forces 13 101 12 [1,4,0,7,11,0,2,0,10,8,6,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step266768 : Forces 13 101 13 [1,4,0,7,0,11,2,0,10,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step266769 : Forces 13 101 13 [1,4,12,7,0,11,2,0,10,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step433676 : Forces 13 101 16 [1,4,0,7,12,11,2,0,10,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step433677 : Forces 13 101 16 [1,4,15,7,12,11,2,0,10,8,6,3] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step433678 : Forces 13 101 16 [1,4,0,7,12,11,2,15,10,8,6,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step407621 : Forces 13 101 15 [1,4,0,7,12,11,2,0,10,8,6,3] [] Required := by
  refine splitGap ?_ step433676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356492 : Forces 13 101 14 [1,4,0,7,12,11,2,0,10,8,6,3] [] Required := by
  refine advance 9 11 ?_ step407621
  decide +kernel

theorem step266770 : Forces 13 101 13 [1,4,0,7,12,11,2,0,10,8,6,3] [] Required := by
  refine advance 5 7 ?_ step356492
  decide +kernel

theorem step266771 : Forces 13 101 13 [1,4,0,7,0,11,2,12,10,8,6,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step178812 : Forces 13 101 12 [1,4,0,7,0,11,2,0,10,8,6,3] [] Required := by
  refine splitGap ?_ step266768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266769⟩, True.intro⟩, step266770⟩, True.intro⟩, True.intro⟩, step266771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178813 : Forces 13 101 12 [1,4,0,7,0,0,2,11,10,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111441 : Forces 13 101 11 [1,4,0,7,0,0,2,0,10,8,6,3] [] Required := by
  refine splitGap ?_ step178809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178810⟩, True.intro⟩, step178811⟩, step178812⟩, True.intro⟩, step178813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59040 : Forces 13 101 10 [1,4,0,7,0,0,2,0,0,8,6,3] [] Required := by
  refine splitGap ?_ step111436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111437⟩, True.intro⟩, step111438⟩, step111439⟩, True.intro⟩, step111440⟩, step111441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27294 : Forces 13 101 9 [1,4,0,7,0,0,2,0,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step59040
  decide +kernel

theorem step27295 : Forces 13 101 9 [1,4,0,0,7,0,2,0,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111442 : Forces 13 101 11 [1,4,8,0,7,0,2,0,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step111443 : Forces 13 101 11 [1,4,8,10,7,0,2,0,0,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step111444 : Forces 13 101 11 [1,4,8,0,7,10,2,0,0,0,6,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step111445 : Forces 13 101 11 [1,4,8,0,7,0,2,10,0,0,6,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step178814 : Forces 13 101 12 [1,4,8,0,7,0,2,0,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step178815 : Forces 13 101 12 [1,4,8,11,7,0,2,0,10,0,6,3] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step178816 : Forces 13 101 12 [1,4,8,0,7,11,2,0,10,0,6,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step178817 : Forces 13 101 12 [1,4,8,0,7,0,2,11,10,0,6,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step407622 : Forces 13 101 15 [1,4,8,0,7,0,2,0,10,11,6,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step407623 : Forces 13 101 15 [1,4,8,14,7,0,2,0,10,11,6,3] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step407624 : Forces 13 101 15 [1,4,8,0,7,14,2,0,10,11,6,3] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step433679 : Forces 13 101 16 [1,4,8,0,7,0,2,14,10,11,6,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step433680 : Forces 13 101 16 [1,4,8,15,7,0,2,14,10,11,6,3] [] Required := by
  refine collision 2 5 8 12 30 ?_
  decide +kernel

theorem step433681 : Forces 13 101 16 [1,4,8,0,7,15,2,14,10,11,6,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step407625 : Forces 13 101 15 [1,4,8,0,7,0,2,14,10,11,6,3] [] Required := by
  refine splitGap ?_ step433679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433680⟩, True.intro⟩, step433681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356493 : Forces 13 101 14 [1,4,8,0,7,0,2,0,10,11,6,3] [] Required := by
  refine splitGap ?_ step407622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407623⟩, True.intro⟩, step407624⟩, True.intro⟩, step407625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266772 : Forces 13 101 13 [1,4,8,0,7,0,2,0,10,11,6,3] [] Required := by
  refine advance 0 3 ?_ step356493
  decide +kernel

theorem step178818 : Forces 13 101 12 [1,4,8,0,7,0,2,0,10,11,6,3] [] Required := by
  refine advance 1 3 ?_ step266772
  decide +kernel

theorem step111446 : Forces 13 101 11 [1,4,8,0,7,0,2,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step178814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178815⟩, True.intro⟩, step178816⟩, True.intro⟩, step178817⟩, True.intro⟩, step178818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111447 : Forces 13 101 11 [1,4,8,0,7,0,2,0,0,10,6,3] [] Required := by
  refine priced 8 [(1,p 0xca64a0e3c731458a41842082102),(2,p 0x2689083873182108)] ?_
  decide +kernel

theorem step59041 : Forces 13 101 10 [1,4,8,0,7,0,2,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step111442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111443⟩, True.intro⟩, step111444⟩, True.intro⟩, step111445⟩, step111446⟩, step111447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27296 : Forces 13 101 9 [1,4,8,0,7,0,2,0,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59041
  decide +kernel

theorem step111448 : Forces 13 101 11 [1,4,0,8,7,0,2,0,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step111449 : Forces 13 101 11 [1,4,10,8,7,0,2,0,0,0,6,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step178819 : Forces 13 101 12 [1,4,0,8,7,10,2,0,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step178820 : Forces 13 101 12 [1,4,11,8,7,10,2,0,0,0,6,3] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step178821 : Forces 13 101 12 [1,4,0,8,7,10,2,11,0,0,6,3] [] Required := by
  refine priced 10003 [(1429,p 0x195494a04a4e2c418820c2),(4285,p 0x2a4a52)] ?_
  decide +kernel

theorem step178822 : Forces 13 101 12 [1,4,0,8,7,10,2,0,11,0,6,3] [] Required := by
  refine priced 9999 [(345,p 0xc98a49931071483094144a083c718838c2),(689,p 0x64c5249928388418420a2c418820c2),(1380,p 0x5294)] ?_
  decide +kernel

theorem step178823 : Forces 13 101 12 [1,4,0,8,7,10,2,0,0,11,6,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step111450 : Forces 13 101 11 [1,4,0,8,7,10,2,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step178819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178821⟩, step178822⟩, step178823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178824 : Forces 13 101 12 [1,4,0,8,7,0,2,10,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step178825 : Forces 13 101 12 [1,4,11,8,7,0,2,10,0,0,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step178826 : Forces 13 101 12 [1,4,0,8,7,11,2,10,0,0,6,3] [] Required := by
  refine priced 10003 [(1429,p 0x195494a04a4e2c418820c2),(4285,p 0x2a4a52)] ?_
  decide +kernel

theorem step356494 : Forces 13 101 14 [1,4,0,8,7,0,2,10,11,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step356495 : Forces 13 101 14 [1,4,13,8,7,0,2,10,11,0,6,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step356496 : Forces 13 101 14 [1,4,0,8,7,13,2,10,11,0,6,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step356497 : Forces 13 101 14 [1,4,0,8,7,0,2,10,11,13,6,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step266773 : Forces 13 101 13 [1,4,0,8,7,0,2,10,11,0,6,3] [] Required := by
  refine splitGap ?_ step356494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356495⟩, True.intro⟩, True.intro⟩, step356496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step356497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178827 : Forces 13 101 12 [1,4,0,8,7,0,2,10,11,0,6,3] [] Required := by
  refine advance 6 8 ?_ step266773
  decide +kernel

theorem step356498 : Forces 13 101 14 [1,4,0,8,7,0,2,10,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step356499 : Forces 13 101 14 [1,4,13,8,7,0,2,10,0,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step356500 : Forces 13 101 14 [1,4,0,8,7,13,2,10,0,11,6,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step407626 : Forces 13 101 15 [1,4,0,8,7,0,2,10,13,11,6,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step407627 : Forces 13 101 15 [1,4,14,8,7,0,2,10,13,11,6,3] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step407628 : Forces 13 101 15 [1,4,0,8,7,14,2,10,13,11,6,3] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step356501 : Forces 13 101 14 [1,4,0,8,7,0,2,10,13,11,6,3] [] Required := by
  refine splitGap ?_ step407626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407627⟩, True.intro⟩, True.intro⟩, step407628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266774 : Forces 13 101 13 [1,4,0,8,7,0,2,10,0,11,6,3] [] Required := by
  refine splitGap ?_ step356498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356499⟩, True.intro⟩, True.intro⟩, step356500⟩, True.intro⟩, True.intro⟩, step356501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178828 : Forces 13 101 12 [1,4,0,8,7,0,2,10,0,11,6,3] [] Required := by
  refine advance 6 8 ?_ step266774
  decide +kernel

theorem step111451 : Forces 13 101 11 [1,4,0,8,7,0,2,10,0,0,6,3] [] Required := by
  refine splitGap ?_ step178824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178825⟩, True.intro⟩, True.intro⟩, step178826⟩, True.intro⟩, True.intro⟩, step178827⟩, step178828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178829 : Forces 13 101 12 [1,4,0,8,7,0,2,0,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178830 : Forces 13 101 12 [1,4,11,8,7,0,2,0,10,0,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step266775 : Forces 13 101 13 [1,4,0,8,7,11,2,0,10,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step266776 : Forces 13 101 13 [1,4,12,8,7,11,2,0,10,0,6,3] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step266777 : Forces 13 101 13 [1,4,0,8,7,11,2,12,10,0,6,3] [] Required := by
  refine priced 9999 [(385,p 0x19314918a40c51c5a8c3c718838c2),(384,p 0xc98a48c520628e3c518828c2)] ?_
  decide +kernel

theorem step266778 : Forces 13 101 13 [1,4,0,8,7,11,2,0,10,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step178831 : Forces 13 101 12 [1,4,0,8,7,11,2,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step266775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266777⟩, True.intro⟩, step266778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266779 : Forces 13 101 13 [1,4,0,8,7,0,2,11,10,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step266780 : Forces 13 101 13 [1,4,12,8,7,0,2,11,10,0,6,3] [] Required := by
  refine priced 5000 [(156,p 0xc98a48c5205a8e4483143988),(469,p 0x64c52452904483143988)] ?_
  decide +kernel

theorem step266781 : Forces 13 101 13 [1,4,0,8,7,12,2,11,10,0,6,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step266782 : Forces 13 101 13 [1,4,0,8,7,0,2,11,10,12,6,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step178832 : Forces 13 101 12 [1,4,0,8,7,0,2,11,10,0,6,3] [] Required := by
  refine splitGap ?_ step266779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266780⟩, True.intro⟩, True.intro⟩, step266781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266783 : Forces 13 101 13 [1,4,0,8,7,0,2,0,10,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266784 : Forces 13 101 13 [1,4,12,8,7,0,2,0,10,11,6,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step266785 : Forces 13 101 13 [1,4,0,8,7,12,2,0,10,11,6,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step266786 : Forces 13 101 13 [1,4,0,8,7,0,2,12,10,11,6,3] [] Required := by
  refine priced 10000 [(430,p 0x4c831441882c518828c2),(645,p 0x44831439882c518828c2),(108,p 0x22398a1c318818c2)] ?_
  decide +kernel

theorem step178833 : Forces 13 101 12 [1,4,0,8,7,0,2,0,10,11,6,3] [] Required := by
  refine splitGap ?_ step266783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266784⟩, True.intro⟩, True.intro⟩, step266785⟩, True.intro⟩, step266786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111452 : Forces 13 101 11 [1,4,0,8,7,0,2,0,10,0,6,3] [] Required := by
  refine splitGap ?_ step178829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178830⟩, True.intro⟩, True.intro⟩, step178831⟩, True.intro⟩, step178832⟩, True.intro⟩, step178833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178834 : Forces 13 101 12 [1,4,0,8,7,0,2,0,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step178835 : Forces 13 101 12 [1,4,11,8,7,0,2,0,0,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step266787 : Forces 13 101 13 [1,4,0,8,7,11,2,0,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step266788 : Forces 13 101 13 [1,4,12,8,7,11,2,0,0,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step266789 : Forces 13 101 13 [1,4,0,8,7,11,2,12,0,10,6,3] [] Required := by
  refine priced 2 [(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step266790 : Forces 13 101 13 [1,4,0,8,7,11,2,0,12,10,6,3] [] Required := by
  refine collision 3 7 8 11 28 ?_
  decide +kernel

theorem step178836 : Forces 13 101 12 [1,4,0,8,7,11,2,0,0,10,6,3] [] Required := by
  refine splitGap ?_ step266787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266789⟩, step266790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266791 : Forces 13 101 13 [1,4,0,8,7,0,2,11,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step266792 : Forces 13 101 13 [1,4,12,8,7,0,2,11,0,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step266793 : Forces 13 101 13 [1,4,0,8,7,12,2,11,0,10,6,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step266794 : Forces 13 101 13 [1,4,0,8,7,0,2,11,12,10,6,3] [] Required := by
  refine priced 10000 [(430,p 0x4c831441882c518828c2),(645,p 0x44831439882c518828c2),(108,p 0x22398a1c318818c2)] ?_
  decide +kernel

theorem step178837 : Forces 13 101 12 [1,4,0,8,7,0,2,11,0,10,6,3] [] Required := by
  refine splitGap ?_ step266791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266792⟩, True.intro⟩, True.intro⟩, step266793⟩, True.intro⟩, True.intro⟩, step266794⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266795 : Forces 13 101 13 [1,4,0,8,7,0,2,0,11,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step266796 : Forces 13 101 13 [1,4,12,8,7,0,2,0,11,10,6,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step266797 : Forces 13 101 13 [1,4,0,8,7,12,2,0,11,10,6,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step266798 : Forces 13 101 13 [1,4,0,8,7,0,2,12,11,10,6,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step178838 : Forces 13 101 12 [1,4,0,8,7,0,2,0,11,10,6,3] [] Required := by
  refine splitGap ?_ step266795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266796⟩, True.intro⟩, True.intro⟩, step266797⟩, True.intro⟩, step266798⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111453 : Forces 13 101 11 [1,4,0,8,7,0,2,0,0,10,6,3] [] Required := by
  refine splitGap ?_ step178834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178835⟩, True.intro⟩, True.intro⟩, step178836⟩, True.intro⟩, step178837⟩, step178838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59042 : Forces 13 101 10 [1,4,0,8,7,0,2,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step111448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111449⟩, True.intro⟩, True.intro⟩, step111450⟩, True.intro⟩, step111451⟩, step111452⟩, step111453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27297 : Forces 13 101 9 [1,4,0,8,7,0,2,0,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step59042
  decide +kernel

end Pure13L101
