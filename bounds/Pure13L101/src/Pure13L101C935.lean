import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33104 : Forces 13 101 9 [1,3,0,6,0,0,0,7,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step33105 : Forces 13 101 9 [1,3,8,6,0,0,0,7,5,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step33106 : Forces 13 101 9 [1,3,0,6,8,0,0,7,5,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step71062 : Forces 13 101 10 [1,3,0,6,0,8,0,7,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71063 : Forces 13 101 10 [1,3,9,6,0,8,0,7,5,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step71064 : Forces 13 101 10 [1,3,0,6,9,8,0,7,5,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step129060 : Forces 13 101 11 [1,3,0,6,0,8,9,7,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step129061 : Forces 13 101 11 [1,3,10,6,0,8,9,7,5,0,0,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step129062 : Forces 13 101 11 [1,3,0,6,10,8,9,7,5,0,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step129063 : Forces 13 101 11 [1,3,0,6,0,8,9,7,5,10,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step129064 : Forces 13 101 11 [1,3,0,6,0,8,9,7,5,0,10,2] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step71065 : Forces 13 101 10 [1,3,0,6,0,8,9,7,5,0,0,2] [] Required := by
  refine splitGap ?_ step129060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129061⟩, True.intro⟩, step129062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129063⟩, step129064⟩, True.intro⟩
  decide +kernel

theorem step71066 : Forces 13 101 10 [1,3,0,6,0,8,0,7,5,9,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step129065 : Forces 13 101 11 [1,3,0,6,0,8,0,7,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step129066 : Forces 13 101 11 [1,3,10,6,0,8,0,7,5,0,9,2] [] Required := by
  refine priced 2 [(2,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step129067 : Forces 13 101 11 [1,3,0,6,10,8,0,7,5,0,9,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step372655 : Forces 13 101 14 [1,3,0,6,0,8,10,7,5,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372656 : Forces 13 101 14 [1,3,13,6,0,8,10,7,5,0,9,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step372657 : Forces 13 101 14 [1,3,0,6,13,8,10,7,5,0,9,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step372658 : Forces 13 101 14 [1,3,0,6,0,8,10,7,5,13,9,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step294492 : Forces 13 101 13 [1,3,0,6,0,8,10,7,5,0,9,2] [] Required := by
  refine splitGap ?_ step372655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372656⟩, True.intro⟩, step372657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203754 : Forces 13 101 12 [1,3,0,6,0,8,10,7,5,0,9,2] [] Required := by
  refine advance 7 9 ?_ step294492
  decide +kernel

theorem step129068 : Forces 13 101 11 [1,3,0,6,0,8,10,7,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203754
  decide +kernel

theorem step129069 : Forces 13 101 11 [1,3,0,6,0,8,0,7,5,10,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step71067 : Forces 13 101 10 [1,3,0,6,0,8,0,7,5,0,9,2] [] Required := by
  refine splitGap ?_ step129065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129066⟩, True.intro⟩, step129067⟩, True.intro⟩, step129068⟩, True.intro⟩, True.intro⟩, step129069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33107 : Forces 13 101 9 [1,3,0,6,0,8,0,7,5,0,0,2] [] Required := by
  refine splitGap ?_ step71062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71063⟩, True.intro⟩, step71064⟩, True.intro⟩, step71065⟩, True.intro⟩, True.intro⟩, step71066⟩, step71067⟩, True.intro⟩
  decide +kernel

theorem step71068 : Forces 13 101 10 [1,3,0,6,0,0,8,7,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step71069 : Forces 13 101 10 [1,3,9,6,0,0,8,7,5,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step71070 : Forces 13 101 10 [1,3,0,6,9,0,8,7,5,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step129070 : Forces 13 101 11 [1,3,0,6,0,9,8,7,5,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step129071 : Forces 13 101 11 [1,3,10,6,0,9,8,7,5,0,0,2] [] Required := by
  refine collision 0 4 6 9 20 ?_
  decide +kernel

theorem step129072 : Forces 13 101 11 [1,3,0,6,10,9,8,7,5,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0x32c98a48c520528e34518828c2),(588,p 0x1964c5245a902c518828c2),(589,p 0xcb252921c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step129073 : Forces 13 101 11 [1,3,0,6,0,9,8,7,5,10,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step129074 : Forces 13 101 11 [1,3,0,6,0,9,8,7,5,0,10,2] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step71071 : Forces 13 101 10 [1,3,0,6,0,9,8,7,5,0,0,2] [] Required := by
  refine splitGap ?_ step129070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129071⟩, True.intro⟩, step129072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129073⟩, step129074⟩, True.intro⟩
  decide +kernel

theorem step71072 : Forces 13 101 10 [1,3,0,6,0,0,8,7,5,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step129075 : Forces 13 101 11 [1,3,0,6,0,0,8,7,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step129076 : Forces 13 101 11 [1,3,10,6,0,0,8,7,5,0,9,2] [] Required := by
  refine collision 0 4 6 9 20 ?_
  decide +kernel

theorem step129077 : Forces 13 101 11 [1,3,0,6,10,0,8,7,5,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step372659 : Forces 13 101 14 [1,3,0,6,0,10,8,7,5,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372660 : Forces 13 101 14 [1,3,13,6,0,10,8,7,5,0,9,2] [] Required := by
  refine priced 5 [(1,p 0x1929491a2948),(1,p 0x294a162948)] ?_
  decide +kernel

theorem step372661 : Forces 13 101 14 [1,3,0,6,13,10,8,7,5,0,9,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step372662 : Forces 13 101 14 [1,3,0,6,0,10,8,7,5,13,9,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step294493 : Forces 13 101 13 [1,3,0,6,0,10,8,7,5,0,9,2] [] Required := by
  refine splitGap ?_ step372659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372660⟩, True.intro⟩, step372661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203755 : Forces 13 101 12 [1,3,0,6,0,10,8,7,5,0,9,2] [] Required := by
  refine advance 7 9 ?_ step294493
  decide +kernel

theorem step129078 : Forces 13 101 11 [1,3,0,6,0,10,8,7,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step203755
  decide +kernel

theorem step129079 : Forces 13 101 11 [1,3,0,6,0,0,8,7,5,10,9,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step71073 : Forces 13 101 10 [1,3,0,6,0,0,8,7,5,0,9,2] [] Required := by
  refine splitGap ?_ step129075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129076⟩, True.intro⟩, step129077⟩, step129078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33108 : Forces 13 101 9 [1,3,0,6,0,0,8,7,5,0,0,2] [] Required := by
  refine splitGap ?_ step71068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71069⟩, True.intro⟩, step71070⟩, step71071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71072⟩, step71073⟩, True.intro⟩
  decide +kernel

theorem step33109 : Forces 13 101 9 [1,3,0,6,0,0,0,7,5,8,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step71074 : Forces 13 101 10 [1,3,0,6,0,0,0,7,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step71075 : Forces 13 101 10 [1,3,9,6,0,0,0,7,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step203756 : Forces 13 101 12 [1,3,0,6,9,0,0,7,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step203757 : Forces 13 101 12 [1,3,11,6,9,0,0,7,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step372663 : Forces 13 101 14 [1,3,0,6,9,11,0,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372664 : Forces 13 101 14 [1,3,13,6,9,11,0,7,5,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step372665 : Forces 13 101 14 [1,3,0,6,9,11,13,7,5,0,8,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step372666 : Forces 13 101 14 [1,3,0,6,9,11,0,7,5,13,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step294494 : Forces 13 101 13 [1,3,0,6,9,11,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372665⟩, True.intro⟩, True.intro⟩, step372666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203758 : Forces 13 101 12 [1,3,0,6,9,11,0,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step294494
  decide +kernel

theorem step372667 : Forces 13 101 14 [1,3,0,6,9,0,11,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372668 : Forces 13 101 14 [1,3,13,6,9,0,11,7,5,0,8,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step415879 : Forces 13 101 15 [1,3,0,6,9,13,11,7,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415880 : Forces 13 101 15 [1,3,14,6,9,13,11,7,5,0,8,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step415881 : Forces 13 101 15 [1,3,0,6,9,13,11,7,5,14,8,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step372669 : Forces 13 101 14 [1,3,0,6,9,13,11,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step415879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372670 : Forces 13 101 14 [1,3,0,6,9,0,11,7,5,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step294495 : Forces 13 101 13 [1,3,0,6,9,0,11,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372668⟩, True.intro⟩, True.intro⟩, step372669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203759 : Forces 13 101 12 [1,3,0,6,9,0,11,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step294495
  decide +kernel

theorem step203760 : Forces 13 101 12 [1,3,0,6,9,0,0,7,5,11,8,2] [] Required := by
  refine priced 9 [(1,p 0x154c731439882c518828c2)] ?_
  decide +kernel

theorem step129080 : Forces 13 101 11 [1,3,0,6,9,0,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step203756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203757⟩, True.intro⟩, True.intro⟩, step203758⟩, step203759⟩, True.intro⟩, True.intro⟩, step203760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71076 : Forces 13 101 10 [1,3,0,6,9,0,0,7,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129080
  decide +kernel

theorem step203761 : Forces 13 101 12 [1,3,0,6,0,9,0,7,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step372671 : Forces 13 101 14 [1,3,11,6,0,9,0,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step372672 : Forces 13 101 14 [1,3,11,6,13,9,0,7,5,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step372673 : Forces 13 101 14 [1,3,11,6,0,9,13,7,5,0,8,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step372674 : Forces 13 101 14 [1,3,11,6,0,9,0,7,5,13,8,2] [] Required := by
  refine collision 0 4 9 11 21 ?_
  decide +kernel

theorem step294496 : Forces 13 101 13 [1,3,11,6,0,9,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372672⟩, True.intro⟩, step372673⟩, True.intro⟩, True.intro⟩, step372674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203762 : Forces 13 101 12 [1,3,11,6,0,9,0,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step294496
  decide +kernel

theorem step372675 : Forces 13 101 14 [1,3,0,6,11,9,0,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372676 : Forces 13 101 14 [1,3,13,6,11,9,0,7,5,0,8,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step372677 : Forces 13 101 14 [1,3,0,6,11,9,13,7,5,0,8,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step372678 : Forces 13 101 14 [1,3,0,6,11,9,0,7,5,13,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step294497 : Forces 13 101 13 [1,3,0,6,11,9,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372677⟩, True.intro⟩, True.intro⟩, step372678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203763 : Forces 13 101 12 [1,3,0,6,11,9,0,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step294497
  decide +kernel

theorem step372679 : Forces 13 101 14 [1,3,0,6,0,9,11,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372680 : Forces 13 101 14 [1,3,13,6,0,9,11,7,5,0,8,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step415882 : Forces 13 101 15 [1,3,0,6,13,9,11,7,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415883 : Forces 13 101 15 [1,3,14,6,13,9,11,7,5,0,8,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step415884 : Forces 13 101 15 [1,3,0,6,13,9,11,7,5,14,8,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step372681 : Forces 13 101 14 [1,3,0,6,13,9,11,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step415882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372682 : Forces 13 101 14 [1,3,0,6,0,9,11,7,5,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step294498 : Forces 13 101 13 [1,3,0,6,0,9,11,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372680⟩, True.intro⟩, step372681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203764 : Forces 13 101 12 [1,3,0,6,0,9,11,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step294498
  decide +kernel

theorem step203765 : Forces 13 101 12 [1,3,0,6,0,9,0,7,5,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step129081 : Forces 13 101 11 [1,3,0,6,0,9,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step203761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203762⟩, True.intro⟩, step203763⟩, True.intro⟩, step203764⟩, True.intro⟩, True.intro⟩, step203765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71077 : Forces 13 101 10 [1,3,0,6,0,9,0,7,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129081
  decide +kernel

theorem step203766 : Forces 13 101 12 [1,3,0,6,0,0,9,7,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step203767 : Forces 13 101 12 [1,3,11,6,0,0,9,7,5,0,8,2] [] Required := by
  refine collision 0 4 6 9 21 ?_
  decide +kernel

theorem step372683 : Forces 13 101 14 [1,3,0,6,11,0,9,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372684 : Forces 13 101 14 [1,3,13,6,11,0,9,7,5,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step415885 : Forces 13 101 15 [1,3,0,6,11,13,9,7,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415886 : Forces 13 101 15 [1,3,14,6,11,13,9,7,5,0,8,2] [] Required := by
  refine collision 1 5 5 9 34 ?_
  decide +kernel

theorem step415887 : Forces 13 101 15 [1,3,0,6,11,13,9,7,5,14,8,2] [] Required := by
  refine collision 4 6 9 12 24 ?_
  decide +kernel

theorem step372685 : Forces 13 101 14 [1,3,0,6,11,13,9,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step415885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372686 : Forces 13 101 14 [1,3,0,6,11,0,9,7,5,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step294499 : Forces 13 101 13 [1,3,0,6,11,0,9,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372684⟩, True.intro⟩, True.intro⟩, step372685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203768 : Forces 13 101 12 [1,3,0,6,11,0,9,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step294499
  decide +kernel

theorem step372687 : Forces 13 101 14 [1,3,0,6,0,11,9,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372688 : Forces 13 101 14 [1,3,13,6,0,11,9,7,5,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step415888 : Forces 13 101 15 [1,3,0,6,13,11,9,7,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415889 : Forces 13 101 15 [1,3,14,6,13,11,9,7,5,0,8,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step415890 : Forces 13 101 15 [1,3,0,6,13,11,9,7,5,14,8,2] [] Required := by
  refine collision 4 6 9 12 24 ?_
  decide +kernel

theorem step372689 : Forces 13 101 14 [1,3,0,6,13,11,9,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step415888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372690 : Forces 13 101 14 [1,3,0,6,0,11,9,7,5,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step294500 : Forces 13 101 13 [1,3,0,6,0,11,9,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372688⟩, True.intro⟩, step372689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203769 : Forces 13 101 12 [1,3,0,6,0,11,9,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step294500
  decide +kernel

theorem step203770 : Forces 13 101 12 [1,3,0,6,0,0,9,7,5,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step129082 : Forces 13 101 11 [1,3,0,6,0,0,9,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step203766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203767⟩, True.intro⟩, step203768⟩, step203769⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71078 : Forces 13 101 10 [1,3,0,6,0,0,9,7,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129082
  decide +kernel

theorem step71079 : Forces 13 101 10 [1,3,0,6,0,0,0,7,5,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step33110 : Forces 13 101 9 [1,3,0,6,0,0,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step71074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71075⟩, True.intro⟩, step71076⟩, step71077⟩, step71078⟩, True.intro⟩, True.intro⟩, step71079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14648 : Forces 13 101 8 [1,3,0,6,0,0,0,7,5,0,0,2] [] Required := by
  refine splitGap ?_ step33104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33105⟩, True.intro⟩, step33106⟩, step33107⟩, step33108⟩, True.intro⟩, True.intro⟩, step33109⟩, step33110⟩, True.intro⟩
  decide +kernel

theorem step33111 : Forces 13 101 9 [1,3,0,6,0,0,0,0,5,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca69a239482c518828c2),(1,p 0xc98b50c5a49a689e314824418820c2),(1,p 0x64c5a89a279a29481c318818c2)] ?_
  decide +kernel

theorem step33112 : Forces 13 101 9 [1,3,8,6,0,0,0,0,5,7,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step71080 : Forces 13 101 10 [1,3,0,6,8,0,0,0,5,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step71081 : Forces 13 101 10 [1,3,9,6,8,0,0,0,5,7,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step129083 : Forces 13 101 11 [1,3,0,6,8,9,0,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129084 : Forces 13 101 11 [1,3,10,6,8,9,0,0,5,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step203771 : Forces 13 101 12 [1,3,0,6,8,9,10,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203772 : Forces 13 101 12 [1,3,11,6,8,9,10,0,5,7,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step203773 : Forces 13 101 12 [1,3,0,6,8,9,10,11,5,7,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step203774 : Forces 13 101 12 [1,3,0,6,8,9,10,0,5,7,11,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step129085 : Forces 13 101 11 [1,3,0,6,8,9,10,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step203771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203773⟩, True.intro⟩, True.intro⟩, step203774⟩, True.intro⟩
  decide +kernel

theorem step129086 : Forces 13 101 11 [1,3,0,6,8,9,0,10,5,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step129087 : Forces 13 101 11 [1,3,0,6,8,9,0,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71082 : Forces 13 101 10 [1,3,0,6,8,9,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129085⟩, step129086⟩, True.intro⟩, True.intro⟩, step129087⟩, True.intro⟩
  decide +kernel

theorem step129088 : Forces 13 101 11 [1,3,0,6,8,0,9,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129089 : Forces 13 101 11 [1,3,10,6,8,0,9,0,5,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step203775 : Forces 13 101 12 [1,3,0,6,8,10,9,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203776 : Forces 13 101 12 [1,3,11,6,8,10,9,0,5,7,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step203777 : Forces 13 101 12 [1,3,0,6,8,10,9,11,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step203778 : Forces 13 101 12 [1,3,0,6,8,10,9,0,5,7,11,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step129090 : Forces 13 101 11 [1,3,0,6,8,10,9,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step203775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203777⟩, True.intro⟩, True.intro⟩, step203778⟩, True.intro⟩
  decide +kernel

theorem step129091 : Forces 13 101 11 [1,3,0,6,8,0,9,10,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129092 : Forces 13 101 11 [1,3,0,6,8,0,9,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71083 : Forces 13 101 10 [1,3,0,6,8,0,9,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129089⟩, True.intro⟩, True.intro⟩, step129090⟩, True.intro⟩, step129091⟩, True.intro⟩, True.intro⟩, step129092⟩, True.intro⟩
  decide +kernel

theorem step71084 : Forces 13 101 10 [1,3,0,6,8,0,0,9,5,7,0,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step71085 : Forces 13 101 10 [1,3,0,6,8,0,0,0,5,7,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x5533c7314318824418820c2),(1666,p 0x89e318c)] ?_
  decide +kernel

theorem step33113 : Forces 13 101 9 [1,3,0,6,8,0,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step71080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71081⟩, True.intro⟩, True.intro⟩, step71082⟩, step71083⟩, step71084⟩, True.intro⟩, True.intro⟩, step71085⟩, True.intro⟩
  decide +kernel

theorem step71086 : Forces 13 101 10 [1,3,0,6,0,8,0,0,5,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71087 : Forces 13 101 10 [1,3,9,6,0,8,0,0,5,7,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step129093 : Forces 13 101 11 [1,3,0,6,9,8,0,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129094 : Forces 13 101 11 [1,3,10,6,9,8,0,0,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step203779 : Forces 13 101 12 [1,3,0,6,9,8,10,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203780 : Forces 13 101 12 [1,3,11,6,9,8,10,0,5,7,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step203781 : Forces 13 101 12 [1,3,0,6,9,8,10,11,5,7,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step203782 : Forces 13 101 12 [1,3,0,6,9,8,10,0,5,7,11,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step129095 : Forces 13 101 11 [1,3,0,6,9,8,10,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step203779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203781⟩, True.intro⟩, True.intro⟩, step203782⟩, True.intro⟩
  decide +kernel

theorem step129096 : Forces 13 101 11 [1,3,0,6,9,8,0,10,5,7,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step129097 : Forces 13 101 11 [1,3,0,6,9,8,0,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71088 : Forces 13 101 10 [1,3,0,6,9,8,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129095⟩, step129096⟩, True.intro⟩, True.intro⟩, step129097⟩, True.intro⟩
  decide +kernel

theorem step71089 : Forces 13 101 10 [1,3,0,6,0,8,9,0,5,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step71090 : Forces 13 101 10 [1,3,0,6,0,8,0,9,5,7,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step129098 : Forces 13 101 11 [1,3,0,6,0,8,0,0,5,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step129099 : Forces 13 101 11 [1,3,10,6,0,8,0,0,5,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step129100 : Forces 13 101 11 [1,3,0,6,10,8,0,0,5,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step129101 : Forces 13 101 11 [1,3,0,6,0,8,10,0,5,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step129102 : Forces 13 101 11 [1,3,0,6,0,8,0,10,5,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71091 : Forces 13 101 10 [1,3,0,6,0,8,0,0,5,7,9,2] [] Required := by
  refine splitGap ?_ step129098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129099⟩, True.intro⟩, step129100⟩, True.intro⟩, step129101⟩, step129102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33114 : Forces 13 101 9 [1,3,0,6,0,8,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step71086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71087⟩, True.intro⟩, step71088⟩, True.intro⟩, step71089⟩, step71090⟩, True.intro⟩, True.intro⟩, step71091⟩, True.intro⟩
  decide +kernel

theorem step71092 : Forces 13 101 10 [1,3,0,6,0,0,8,0,5,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71093 : Forces 13 101 10 [1,3,9,6,0,0,8,0,5,7,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step129103 : Forces 13 101 11 [1,3,0,6,9,0,8,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129104 : Forces 13 101 11 [1,3,10,6,9,0,8,0,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step203783 : Forces 13 101 12 [1,3,0,6,9,10,8,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step203784 : Forces 13 101 12 [1,3,11,6,9,10,8,0,5,7,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step203785 : Forces 13 101 12 [1,3,0,6,9,10,8,11,5,7,0,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step203786 : Forces 13 101 12 [1,3,0,6,9,10,8,0,5,7,11,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step129105 : Forces 13 101 11 [1,3,0,6,9,10,8,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step203783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203785⟩, True.intro⟩, True.intro⟩, step203786⟩, True.intro⟩
  decide +kernel

theorem step129106 : Forces 13 101 11 [1,3,0,6,9,0,8,10,5,7,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step129107 : Forces 13 101 11 [1,3,0,6,9,0,8,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71094 : Forces 13 101 10 [1,3,0,6,9,0,8,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129104⟩, True.intro⟩, True.intro⟩, step129105⟩, True.intro⟩, step129106⟩, True.intro⟩, True.intro⟩, step129107⟩, True.intro⟩
  decide +kernel

theorem step71095 : Forces 13 101 10 [1,3,0,6,0,9,8,0,5,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step71096 : Forces 13 101 10 [1,3,0,6,0,0,8,9,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step71097 : Forces 13 101 10 [1,3,0,6,0,0,8,0,5,7,9,2] [] Required := by
  refine priced 10000 [(526,p 0x64a41c89e39482c418820c2),(1053,p 0x54941c79e314824418820c2),(1053,p 0x1a294a)] ?_
  decide +kernel

theorem step33115 : Forces 13 101 9 [1,3,0,6,0,0,8,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step71092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71093⟩, True.intro⟩, step71094⟩, step71095⟩, True.intro⟩, step71096⟩, True.intro⟩, True.intro⟩, step71097⟩, True.intro⟩
  decide +kernel

theorem step33116 : Forces 13 101 9 [1,3,0,6,0,0,0,8,5,7,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step33117 : Forces 13 101 9 [1,3,0,6,0,0,0,0,5,7,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xaa679e314824418820c2),(1666,p 0x2279a294a)] ?_
  decide +kernel

theorem step14649 : Forces 13 101 8 [1,3,0,6,0,0,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step33111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33112⟩, True.intro⟩, step33113⟩, step33114⟩, step33115⟩, step33116⟩, True.intro⟩, True.intro⟩, step33117⟩, True.intro⟩
  decide +kernel

end Pure13L101
