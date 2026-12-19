import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23145 : Forces 13 101 9 [1,2,0,5,0,7,0,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23146 : Forces 13 101 9 [1,2,8,5,0,7,0,0,0,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb299273111ca40a51852882942),(1,p 0xc98b5194d320e61e3148),(1,p 0xc98b5134d11ce61a2948)] ?_
  decide +kernel

theorem step23147 : Forces 13 101 9 [1,2,0,5,8,7,0,0,0,6,0,4] [] Required := by
  refine priced 10002 [(526,p 0x64c5a8cb2b94730839441c834618830c2),(176,p 0x64c5a8caa890730739439c82c518828c2),(351,p 0x64c5a8caa890730739439c824418820c2)] ?_
  decide +kernel

theorem step51654 : Forces 13 101 10 [1,2,0,5,0,7,8,0,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step51655 : Forces 13 101 10 [1,2,9,5,0,7,8,0,0,6,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d0714831320a41051862883142),(104,p 0x3262d46592d071483131ca40e51862883142),(48,p 0x3262d46592d071483111ca40e51862883142),(19,p 0x3262d46592d071083111ca40e51852882942),(200,p 0x3262d46592d0710831118a40c51852882942),(200,p 0x3262d4659290710831118a40c51852882942),(19,p 0x3262d4657290710831118a40c51852882942),(19,p 0x3262d4657210710830f18a40a51852882942),(57,p 0xc98b5195c841c420c3c52902946),(38,p 0xc98b51954841c420c3c52902946),(19,p 0xc98b51554841c420c3452902946),(915,p 0xc98b51544841c314a)] ?_
  decide +kernel

theorem step51656 : Forces 13 101 10 [1,2,0,5,9,7,8,0,0,6,0,4] [] Required := by
  refine priced 10002 [(139,p 0x3262d46592d07148309414420834618830c2),(417,p 0x3262d46572907128308414420834618830c2),(555,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step102694 : Forces 13 101 11 [1,2,0,5,0,7,8,9,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step102695 : Forces 13 101 11 [1,2,10,5,0,7,8,9,0,6,0,4] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step102696 : Forces 13 101 11 [1,2,0,5,10,7,8,9,0,6,0,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step102697 : Forces 13 101 11 [1,2,0,5,0,7,8,9,10,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step168538 : Forces 13 101 12 [1,2,0,5,0,7,8,9,0,6,10,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168539 : Forces 13 101 12 [1,2,11,5,0,7,8,9,0,6,10,4] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step168540 : Forces 13 101 12 [1,2,0,5,11,7,8,9,0,6,10,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step168541 : Forces 13 101 12 [1,2,0,5,0,7,8,9,11,6,10,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step102698 : Forces 13 101 11 [1,2,0,5,0,7,8,9,0,6,10,4] [] Required := by
  refine splitGap ?_ step168538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168539⟩, True.intro⟩, step168540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51657 : Forces 13 101 10 [1,2,0,5,0,7,8,9,0,6,0,4] [] Required := by
  refine splitGap ?_ step102694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102695⟩, True.intro⟩, step102696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102697⟩, True.intro⟩, step102698⟩, True.intro⟩
  decide +kernel

theorem step51658 : Forces 13 101 10 [1,2,0,5,0,7,8,0,9,6,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step51659 : Forces 13 101 10 [1,2,0,5,0,7,8,0,0,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step23148 : Forces 13 101 9 [1,2,0,5,0,7,8,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step51654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51655⟩, True.intro⟩, step51656⟩, True.intro⟩, True.intro⟩, step51657⟩, step51658⟩, True.intro⟩, step51659⟩, True.intro⟩
  decide +kernel

theorem step51660 : Forces 13 101 10 [1,2,0,5,0,7,0,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51661 : Forces 13 101 10 [1,2,9,5,0,7,0,8,0,6,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0b94731320a41051862883142),(104,p 0x3262d464c4a0b9473131ca40e51862883142),(48,p 0x3262d464c4a0b9473111ca40e51862883142),(19,p 0x3262d464c4a0b9073111ca40e51852882942),(200,p 0x3262d464c4a0b90731118a40c51852882942),(200,p 0x3262d464c4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0890730f18a40a51852882942),(57,p 0xc98b5192d282241cc3c52902946),(38,p 0xc98b51929282241cc3c52902946),(19,p 0xc98b51529282241cc3452902946),(915,p 0x64c5a85252447398314a)] ?_
  decide +kernel

theorem step51662 : Forces 13 101 10 [1,2,0,5,9,7,0,8,0,6,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step102699 : Forces 13 101 11 [1,2,0,5,0,7,9,8,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step102700 : Forces 13 101 11 [1,2,10,5,0,7,9,8,0,6,0,4] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step102701 : Forces 13 101 11 [1,2,0,5,10,7,9,8,0,6,0,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step102702 : Forces 13 101 11 [1,2,0,5,0,7,9,8,10,6,0,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step102703 : Forces 13 101 11 [1,2,0,5,0,7,9,8,0,6,10,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step51663 : Forces 13 101 10 [1,2,0,5,0,7,9,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step102699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102700⟩, True.intro⟩, step102701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102702⟩, True.intro⟩, step102703⟩, True.intro⟩
  decide +kernel

theorem step51664 : Forces 13 101 10 [1,2,0,5,0,7,0,8,9,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step102704 : Forces 13 101 11 [1,2,0,5,0,7,0,8,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102705 : Forces 13 101 11 [1,2,10,5,0,7,0,8,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102706 : Forces 13 101 11 [1,2,0,5,10,7,0,8,0,6,9,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step168542 : Forces 13 101 12 [1,2,0,5,0,7,10,8,0,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168543 : Forces 13 101 12 [1,2,11,5,0,7,10,8,0,6,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step168544 : Forces 13 101 12 [1,2,0,5,11,7,10,8,0,6,9,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step168545 : Forces 13 101 12 [1,2,0,5,0,7,10,8,11,6,9,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step102707 : Forces 13 101 11 [1,2,0,5,0,7,10,8,0,6,9,4] [] Required := by
  refine splitGap ?_ step168542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168543⟩, True.intro⟩, step168544⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102708 : Forces 13 101 11 [1,2,0,5,0,7,0,8,10,6,9,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step51665 : Forces 13 101 10 [1,2,0,5,0,7,0,8,0,6,9,4] [] Required := by
  refine splitGap ?_ step102704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102705⟩, True.intro⟩, step102706⟩, True.intro⟩, step102707⟩, True.intro⟩, step102708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23149 : Forces 13 101 9 [1,2,0,5,0,7,0,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step51660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51661⟩, True.intro⟩, step51662⟩, True.intro⟩, step51663⟩, True.intro⟩, step51664⟩, True.intro⟩, step51665⟩, True.intro⟩
  decide +kernel

theorem step23150 : Forces 13 101 9 [1,2,0,5,0,7,0,0,8,6,0,4] [] Required := by
  refine priced 9999 [(217,p 0x64c5a862d265524e622394834618830c2),(218,p 0x64c5a862d265524e622394834518828c2),(435,p 0x64c5a862d255320e61e394824418820c2),(434,p 0x64c5a862d255320e61e314824418820c2)] ?_
  decide +kernel

theorem step51666 : Forces 13 101 10 [1,2,0,5,0,7,0,0,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51667 : Forces 13 101 10 [1,2,9,5,0,7,0,0,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51668 : Forces 13 101 10 [1,2,0,5,9,7,0,0,0,6,8,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step102709 : Forces 13 101 11 [1,2,0,5,0,7,9,0,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step102710 : Forces 13 101 11 [1,2,10,5,0,7,9,0,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step168546 : Forces 13 101 12 [1,2,0,5,10,7,9,0,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step168547 : Forces 13 101 12 [1,2,11,5,10,7,9,0,0,6,8,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step350230 : Forces 13 101 14 [1,2,0,5,10,7,9,11,0,6,8,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350231 : Forces 13 101 14 [1,2,13,5,10,7,9,11,0,6,8,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step350232 : Forces 13 101 14 [1,2,0,5,10,7,9,11,13,6,8,4] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step255993 : Forces 13 101 13 [1,2,0,5,10,7,9,11,0,6,8,4] [] Required := by
  refine splitGap ?_ step350230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168548 : Forces 13 101 12 [1,2,0,5,10,7,9,11,0,6,8,4] [] Required := by
  refine advance 10 12 ?_ step255993
  decide +kernel

theorem step168549 : Forces 13 101 12 [1,2,0,5,10,7,9,0,11,6,8,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step102711 : Forces 13 101 11 [1,2,0,5,10,7,9,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step168546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168548⟩, step168549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168550 : Forces 13 101 12 [1,2,0,5,0,7,9,10,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168551 : Forces 13 101 12 [1,2,11,5,0,7,9,10,0,6,8,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step168552 : Forces 13 101 12 [1,2,0,5,11,7,9,10,0,6,8,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step168553 : Forces 13 101 12 [1,2,0,5,0,7,9,10,11,6,8,4] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step102712 : Forces 13 101 11 [1,2,0,5,0,7,9,10,0,6,8,4] [] Required := by
  refine splitGap ?_ step168550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168551⟩, True.intro⟩, step168552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102713 : Forces 13 101 11 [1,2,0,5,0,7,9,0,10,6,8,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step51669 : Forces 13 101 10 [1,2,0,5,0,7,9,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step102709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102710⟩, True.intro⟩, step102711⟩, True.intro⟩, True.intro⟩, step102712⟩, step102713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102714 : Forces 13 101 11 [1,2,0,5,0,7,0,9,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102715 : Forces 13 101 11 [1,2,10,5,0,7,0,9,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step168554 : Forces 13 101 12 [1,2,0,5,10,7,0,9,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step168555 : Forces 13 101 12 [1,2,11,5,10,7,0,9,0,6,8,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step168556 : Forces 13 101 12 [1,2,0,5,10,7,11,9,0,6,8,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step168557 : Forces 13 101 12 [1,2,0,5,10,7,0,9,11,6,8,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step102716 : Forces 13 101 11 [1,2,0,5,10,7,0,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step168554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168555⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168556⟩, True.intro⟩, step168557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168558 : Forces 13 101 12 [1,2,0,5,0,7,10,9,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168559 : Forces 13 101 12 [1,2,11,5,0,7,10,9,0,6,8,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step168560 : Forces 13 101 12 [1,2,0,5,11,7,10,9,0,6,8,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step168561 : Forces 13 101 12 [1,2,0,5,0,7,10,9,11,6,8,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step102717 : Forces 13 101 11 [1,2,0,5,0,7,10,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step168558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168559⟩, True.intro⟩, step168560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102718 : Forces 13 101 11 [1,2,0,5,0,7,0,9,10,6,8,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step51670 : Forces 13 101 10 [1,2,0,5,0,7,0,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step102714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102715⟩, True.intro⟩, step102716⟩, True.intro⟩, step102717⟩, True.intro⟩, step102718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51671 : Forces 13 101 10 [1,2,0,5,0,7,0,0,9,6,8,4] [] Required := by
  refine priced 10002 [(833,p 0x5d320e61e394824418820c2),(834,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step23151 : Forces 13 101 9 [1,2,0,5,0,7,0,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step51666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51667⟩, True.intro⟩, step51668⟩, True.intro⟩, step51669⟩, step51670⟩, step51671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10712 : Forces 13 101 8 [1,2,0,5,0,7,0,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step23145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23146⟩, True.intro⟩, step23147⟩, True.intro⟩, step23148⟩, step23149⟩, step23150⟩, True.intro⟩, step23151⟩, True.intro⟩
  decide +kernel

theorem step23152 : Forces 13 101 9 [1,2,0,5,0,0,7,0,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step23153 : Forces 13 101 9 [1,2,8,5,0,0,7,0,0,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step23154 : Forces 13 101 9 [1,2,0,5,8,0,7,0,0,6,0,4] [] Required := by
  refine priced 10000 [(370,p 0x64c5a8cae520e4c831441882c518828c2),(371,p 0x64c5a8cae520e4c831439882c518828c2),(370,p 0x64c5a8caa4a0e44731439882c518828c2),(370,p 0xb5ac318c)] ?_
  decide +kernel

theorem step51672 : Forces 13 101 10 [1,2,0,5,0,8,7,0,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step51673 : Forces 13 101 10 [1,2,9,5,0,8,7,0,0,6,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d0714831320a41051862883142),(104,p 0x3262d46592d071483131ca40e51862883142),(48,p 0x3262d46592d071483111ca40e51862883142),(19,p 0x3262d46592d071083111ca40e51852882942),(200,p 0x3262d46592d0710831118a40c51852882942),(200,p 0x3262d4659290710831118a40c51852882942),(19,p 0x3262d4657290710831118a40c51852882942),(19,p 0x3262d4657210710830f18a40a51852882942),(57,p 0xc98b5195c841c420c3c52902946),(38,p 0xc98b51954841c420c3c52902946),(19,p 0xc98b51554841c420c3452902946),(915,p 0xc98b51544841c314a)] ?_
  decide +kernel

theorem step51674 : Forces 13 101 10 [1,2,0,5,9,8,7,0,0,6,0,4] [] Required := by
  refine priced 10002 [(139,p 0x3262d46592d07148309414420834618830c2),(417,p 0x3262d46572907128308414420834618830c2),(555,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step102719 : Forces 13 101 11 [1,2,0,5,0,8,7,9,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step102720 : Forces 13 101 11 [1,2,10,5,0,8,7,9,0,6,0,4] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step102721 : Forces 13 101 11 [1,2,0,5,10,8,7,9,0,6,0,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step102722 : Forces 13 101 11 [1,2,0,5,0,8,7,9,10,6,0,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step102723 : Forces 13 101 11 [1,2,0,5,0,8,7,9,0,6,10,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step51675 : Forces 13 101 10 [1,2,0,5,0,8,7,9,0,6,0,4] [] Required := by
  refine splitGap ?_ step102719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102720⟩, True.intro⟩, step102721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102722⟩, True.intro⟩, step102723⟩, True.intro⟩
  decide +kernel

theorem step51676 : Forces 13 101 10 [1,2,0,5,0,8,7,0,9,6,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step51677 : Forces 13 101 10 [1,2,0,5,0,8,7,0,0,6,9,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step23155 : Forces 13 101 9 [1,2,0,5,0,8,7,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step51672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51673⟩, True.intro⟩, step51674⟩, True.intro⟩, True.intro⟩, step51675⟩, step51676⟩, True.intro⟩, step51677⟩, True.intro⟩
  decide +kernel

theorem step51678 : Forces 13 101 10 [1,2,0,5,0,0,7,8,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step51679 : Forces 13 101 10 [1,2,9,5,0,0,7,8,0,6,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e55320a41051862883142),(104,p 0x3262d464c4a05a4e5531ca40e51862883142),(48,p 0x3262d464c4a05a4e5511ca40e51862883142),(19,p 0x3262d464c4a05a4e4511ca40e51852882942),(200,p 0x3262d464c4a05a4e45118a40c51852882942),(200,p 0x3262d464c4a0524e45118a40c51852882942),(19,p 0x3262d464b4a0524e45118a40c51852882942),(19,p 0x19316a325a5044f18a40a51852882942),(57,p 0x64c5a8c9694113c52902946),(38,p 0x64c5a8c9494113c52902946),(19,p 0x64c5a8a9494113452902946),(915,p 0x3262d429291e314a)] ?_
  decide +kernel

theorem step51680 : Forces 13 101 10 [1,2,0,5,9,0,7,8,0,6,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step102724 : Forces 13 101 11 [1,2,0,5,0,9,7,8,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step102725 : Forces 13 101 11 [1,2,10,5,0,9,7,8,0,6,0,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step102726 : Forces 13 101 11 [1,2,0,5,10,9,7,8,0,6,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step102727 : Forces 13 101 11 [1,2,0,5,0,9,7,8,10,6,0,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step102728 : Forces 13 101 11 [1,2,0,5,0,9,7,8,0,6,10,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step51681 : Forces 13 101 10 [1,2,0,5,0,9,7,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step102724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102725⟩, True.intro⟩, step102726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102727⟩, True.intro⟩, step102728⟩, True.intro⟩
  decide +kernel

theorem step51682 : Forces 13 101 10 [1,2,0,5,0,0,7,8,9,6,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step51683 : Forces 13 101 10 [1,2,0,5,0,0,7,8,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step23156 : Forces 13 101 9 [1,2,0,5,0,0,7,8,0,6,0,4] [] Required := by
  refine splitGap ?_ step51678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51679⟩, True.intro⟩, step51680⟩, step51681⟩, True.intro⟩, True.intro⟩, step51682⟩, True.intro⟩, step51683⟩, True.intro⟩
  decide +kernel

theorem step23157 : Forces 13 101 9 [1,2,0,5,0,0,7,0,8,6,0,4] [] Required := by
  refine priced 9997 [(56,p 0x64c5a862d264b41c9a239482c518828c2),(57,p 0x64c5a862d264b41c99e39482c518828c2),(395,p 0x64c5a862d254a41c89e39482c518828c2),(509,p 0x64c5a862d254a41c89e394824418820c2),(339,p 0x64c5a862d254941c89e394824418820c2),(56,p 0x64c5a862d254941c89e314824418820c2)] ?_
  decide +kernel

theorem step51684 : Forces 13 101 10 [1,2,0,5,0,0,7,0,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step51685 : Forces 13 101 10 [1,2,9,5,0,0,7,0,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51686 : Forces 13 101 10 [1,2,0,5,9,0,7,0,0,6,8,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step102729 : Forces 13 101 11 [1,2,0,5,0,9,7,0,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step102730 : Forces 13 101 11 [1,2,10,5,0,9,7,0,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step168562 : Forces 13 101 12 [1,2,0,5,10,9,7,0,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step168563 : Forces 13 101 12 [1,2,11,5,10,9,7,0,0,6,8,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step168564 : Forces 13 101 12 [1,2,0,5,10,9,7,11,0,6,8,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step168565 : Forces 13 101 12 [1,2,0,5,10,9,7,0,11,6,8,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c420c24418820c2)] ?_
  decide +kernel

theorem step102731 : Forces 13 101 11 [1,2,0,5,10,9,7,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step168562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168564⟩, step168565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168566 : Forces 13 101 12 [1,2,0,5,0,9,7,10,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168567 : Forces 13 101 12 [1,2,11,5,0,9,7,10,0,6,8,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step168568 : Forces 13 101 12 [1,2,0,5,11,9,7,10,0,6,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step168569 : Forces 13 101 12 [1,2,0,5,0,9,7,10,11,6,8,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step102732 : Forces 13 101 11 [1,2,0,5,0,9,7,10,0,6,8,4] [] Required := by
  refine splitGap ?_ step168566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168567⟩, True.intro⟩, step168568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102733 : Forces 13 101 11 [1,2,0,5,0,9,7,0,10,6,8,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step51687 : Forces 13 101 10 [1,2,0,5,0,9,7,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step102729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102730⟩, True.intro⟩, step102731⟩, True.intro⟩, True.intro⟩, step102732⟩, step102733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102734 : Forces 13 101 11 [1,2,0,5,0,0,7,9,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step102735 : Forces 13 101 11 [1,2,10,5,0,0,7,9,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step168570 : Forces 13 101 12 [1,2,0,5,10,0,7,9,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168571 : Forces 13 101 12 [1,2,11,5,10,0,7,9,0,6,8,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step168572 : Forces 13 101 12 [1,2,0,5,10,11,7,9,0,6,8,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step168573 : Forces 13 101 12 [1,2,0,5,10,0,7,9,11,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step102736 : Forces 13 101 11 [1,2,0,5,10,0,7,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step168570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168571⟩, True.intro⟩, True.intro⟩, step168572⟩, True.intro⟩, True.intro⟩, step168573⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168574 : Forces 13 101 12 [1,2,0,5,0,10,7,9,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168575 : Forces 13 101 12 [1,2,11,5,0,10,7,9,0,6,8,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step168576 : Forces 13 101 12 [1,2,0,5,11,10,7,9,0,6,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step168577 : Forces 13 101 12 [1,2,0,5,0,10,7,9,11,6,8,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step102737 : Forces 13 101 11 [1,2,0,5,0,10,7,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step168574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168575⟩, True.intro⟩, step168576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102738 : Forces 13 101 11 [1,2,0,5,0,0,7,9,10,6,8,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step51688 : Forces 13 101 10 [1,2,0,5,0,0,7,9,0,6,8,4] [] Required := by
  refine splitGap ?_ step102734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102735⟩, True.intro⟩, step102736⟩, step102737⟩, True.intro⟩, True.intro⟩, step102738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51689 : Forces 13 101 10 [1,2,0,5,0,0,7,0,9,6,8,4] [] Required := by
  refine priced 9999 [(156,p 0x64a41c9a239482c518828c2),(313,p 0x5ca41c89e39482c518828c2),(156,p 0x54a41c89e39482c418820c2),(625,p 0x54941c89e394824418820c2),(156,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step23158 : Forces 13 101 9 [1,2,0,5,0,0,7,0,0,6,8,4] [] Required := by
  refine splitGap ?_ step51684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51685⟩, True.intro⟩, step51686⟩, step51687⟩, True.intro⟩, step51688⟩, step51689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10713 : Forces 13 101 8 [1,2,0,5,0,0,7,0,0,6,0,4] [] Required := by
  refine splitGap ?_ step23152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23153⟩, True.intro⟩, step23154⟩, step23155⟩, True.intro⟩, step23156⟩, step23157⟩, True.intro⟩, step23158⟩, True.intro⟩
  decide +kernel

theorem step23159 : Forces 13 101 9 [1,2,0,5,0,0,0,7,0,6,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step23160 : Forces 13 101 9 [1,2,8,5,0,0,0,7,0,6,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134d11ca40a51852882942),(1,p 0xc98b51925282689e3148),(1,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step23161 : Forces 13 101 9 [1,2,0,5,8,0,0,7,0,6,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step51690 : Forces 13 101 10 [1,2,0,5,0,8,0,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51691 : Forces 13 101 10 [1,2,9,5,0,8,0,7,0,6,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0b94731320a41051862883142),(104,p 0x3262d464c4a0b9473131ca40e51862883142),(48,p 0x3262d464c4a0b9473111ca40e51862883142),(19,p 0x3262d464c4a0b9073111ca40e51852882942),(200,p 0x3262d464c4a0b90731118a40c51852882942),(200,p 0x3262d464c4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0a90731118a40c51852882942),(19,p 0x3262d464b4a0890730f18a40a51852882942),(57,p 0xc98b5192d282241cc3c52902946),(38,p 0xc98b51929282241cc3c52902946),(19,p 0xc98b51529282241cc3452902946),(915,p 0x64c5a85252447398314a)] ?_
  decide +kernel

theorem step51692 : Forces 13 101 10 [1,2,0,5,9,8,0,7,0,6,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step102739 : Forces 13 101 11 [1,2,0,5,0,8,9,7,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step102740 : Forces 13 101 11 [1,2,10,5,0,8,9,7,0,6,0,4] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step102741 : Forces 13 101 11 [1,2,0,5,10,8,9,7,0,6,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c98940a49c4a4c34618830c2),(334,p 0x64c5a8c98940949c4a4c2c518828c2),(333,p 0x64c5a8c96940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step102742 : Forces 13 101 11 [1,2,0,5,0,8,9,7,10,6,0,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step102743 : Forces 13 101 11 [1,2,0,5,0,8,9,7,0,6,10,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step51693 : Forces 13 101 10 [1,2,0,5,0,8,9,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step102739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102740⟩, True.intro⟩, step102741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102742⟩, True.intro⟩, step102743⟩, True.intro⟩
  decide +kernel

theorem step51694 : Forces 13 101 10 [1,2,0,5,0,8,0,7,9,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step102744 : Forces 13 101 11 [1,2,0,5,0,8,0,7,0,6,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102745 : Forces 13 101 11 [1,2,10,5,0,8,0,7,0,6,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102746 : Forces 13 101 11 [1,2,0,5,10,8,0,7,0,6,9,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step168578 : Forces 13 101 12 [1,2,0,5,0,8,10,7,0,6,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168579 : Forces 13 101 12 [1,2,11,5,0,8,10,7,0,6,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step168580 : Forces 13 101 12 [1,2,0,5,11,8,10,7,0,6,9,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step168581 : Forces 13 101 12 [1,2,0,5,0,8,10,7,11,6,9,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step102747 : Forces 13 101 11 [1,2,0,5,0,8,10,7,0,6,9,4] [] Required := by
  refine splitGap ?_ step168578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168579⟩, True.intro⟩, step168580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102748 : Forces 13 101 11 [1,2,0,5,0,8,0,7,10,6,9,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step51695 : Forces 13 101 10 [1,2,0,5,0,8,0,7,0,6,9,4] [] Required := by
  refine splitGap ?_ step102744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102745⟩, True.intro⟩, step102746⟩, True.intro⟩, step102747⟩, True.intro⟩, step102748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23162 : Forces 13 101 9 [1,2,0,5,0,8,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step51690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51691⟩, True.intro⟩, step51692⟩, True.intro⟩, step51693⟩, True.intro⟩, step51694⟩, True.intro⟩, step51695⟩, True.intro⟩
  decide +kernel

theorem step51696 : Forces 13 101 10 [1,2,0,5,0,0,8,7,0,6,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step51697 : Forces 13 101 10 [1,2,9,5,0,0,8,7,0,6,0,4] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e55320a41051862883142),(104,p 0x3262d464c4a05a4e5531ca40e51862883142),(48,p 0x3262d464c4a05a4e5511ca40e51862883142),(19,p 0x3262d464c4a05a4e4511ca40e51852882942),(200,p 0x3262d464c4a05a4e45118a40c51852882942),(200,p 0x3262d464c4a0524e45118a40c51852882942),(19,p 0x3262d464b4a0524e45118a40c51852882942),(19,p 0x19316a325a5044f18a40a51852882942),(57,p 0x64c5a8c9694113c52902946),(38,p 0x64c5a8c9494113c52902946),(19,p 0x64c5a8a9494113452902946),(915,p 0x3262d429291e314a)] ?_
  decide +kernel

theorem step51698 : Forces 13 101 10 [1,2,0,5,9,0,8,7,0,6,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step102749 : Forces 13 101 11 [1,2,0,5,0,9,8,7,0,6,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step102750 : Forces 13 101 11 [1,2,10,5,0,9,8,7,0,6,0,4] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step102751 : Forces 13 101 11 [1,2,0,5,10,9,8,7,0,6,0,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step102752 : Forces 13 101 11 [1,2,0,5,0,9,8,7,10,6,0,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step168582 : Forces 13 101 12 [1,2,0,5,0,9,8,7,0,6,10,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168583 : Forces 13 101 12 [1,2,11,5,0,9,8,7,0,6,10,4] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step168584 : Forces 13 101 12 [1,2,0,5,11,9,8,7,0,6,10,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step168585 : Forces 13 101 12 [1,2,0,5,0,9,8,7,11,6,10,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step102753 : Forces 13 101 11 [1,2,0,5,0,9,8,7,0,6,10,4] [] Required := by
  refine splitGap ?_ step168582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168583⟩, True.intro⟩, step168584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51699 : Forces 13 101 10 [1,2,0,5,0,9,8,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step102749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102750⟩, True.intro⟩, step102751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102752⟩, True.intro⟩, step102753⟩, True.intro⟩
  decide +kernel

theorem step51700 : Forces 13 101 10 [1,2,0,5,0,0,8,7,9,6,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step51701 : Forces 13 101 10 [1,2,0,5,0,0,8,7,0,6,9,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step23163 : Forces 13 101 9 [1,2,0,5,0,0,8,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step51696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51697⟩, True.intro⟩, step51698⟩, step51699⟩, True.intro⟩, True.intro⟩, step51700⟩, True.intro⟩, step51701⟩, True.intro⟩
  decide +kernel

theorem step23164 : Forces 13 101 9 [1,2,0,5,0,0,0,7,8,6,0,4] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step51702 : Forces 13 101 10 [1,2,0,5,0,0,0,7,0,6,8,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step51703 : Forces 13 101 10 [1,2,9,5,0,0,0,7,0,6,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51704 : Forces 13 101 10 [1,2,0,5,9,0,0,7,0,6,8,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step102754 : Forces 13 101 11 [1,2,0,5,0,9,0,7,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step102755 : Forces 13 101 11 [1,2,10,5,0,9,0,7,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step168586 : Forces 13 101 12 [1,2,0,5,10,9,0,7,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step168587 : Forces 13 101 12 [1,2,11,5,10,9,0,7,0,6,8,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step168588 : Forces 13 101 12 [1,2,0,5,10,9,11,7,0,6,8,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step168589 : Forces 13 101 12 [1,2,0,5,10,9,0,7,11,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step102756 : Forces 13 101 11 [1,2,0,5,10,9,0,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step168586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168588⟩, True.intro⟩, step168589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168590 : Forces 13 101 12 [1,2,0,5,0,9,10,7,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168591 : Forces 13 101 12 [1,2,11,5,0,9,10,7,0,6,8,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step350233 : Forces 13 101 14 [1,2,0,5,11,9,10,7,0,6,8,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350234 : Forces 13 101 14 [1,2,13,5,11,9,10,7,0,6,8,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step350235 : Forces 13 101 14 [1,2,0,5,11,9,10,7,13,6,8,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step255994 : Forces 13 101 13 [1,2,0,5,11,9,10,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step350233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168592 : Forces 13 101 12 [1,2,0,5,11,9,10,7,0,6,8,4] [] Required := by
  refine advance 10 12 ?_ step255994
  decide +kernel

theorem step168593 : Forces 13 101 12 [1,2,0,5,0,9,10,7,11,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step102757 : Forces 13 101 11 [1,2,0,5,0,9,10,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step168590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168591⟩, True.intro⟩, step168592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102758 : Forces 13 101 11 [1,2,0,5,0,9,0,7,10,6,8,4] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step51705 : Forces 13 101 10 [1,2,0,5,0,9,0,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step102754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102755⟩, True.intro⟩, step102756⟩, True.intro⟩, step102757⟩, True.intro⟩, step102758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102759 : Forces 13 101 11 [1,2,0,5,0,0,9,7,0,6,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step102760 : Forces 13 101 11 [1,2,10,5,0,0,9,7,0,6,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step168594 : Forces 13 101 12 [1,2,0,5,10,0,9,7,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168595 : Forces 13 101 12 [1,2,11,5,10,0,9,7,0,6,8,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step350236 : Forces 13 101 14 [1,2,0,5,10,11,9,7,0,6,8,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350237 : Forces 13 101 14 [1,2,13,5,10,11,9,7,0,6,8,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step350238 : Forces 13 101 14 [1,2,0,5,10,11,9,7,13,6,8,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step255995 : Forces 13 101 13 [1,2,0,5,10,11,9,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step350236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168596 : Forces 13 101 12 [1,2,0,5,10,11,9,7,0,6,8,4] [] Required := by
  refine advance 10 12 ?_ step255995
  decide +kernel

theorem step168597 : Forces 13 101 12 [1,2,0,5,10,0,9,7,11,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step102761 : Forces 13 101 11 [1,2,0,5,10,0,9,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step168594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168595⟩, True.intro⟩, True.intro⟩, step168596⟩, True.intro⟩, True.intro⟩, step168597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168598 : Forces 13 101 12 [1,2,0,5,0,10,9,7,0,6,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step168599 : Forces 13 101 12 [1,2,11,5,0,10,9,7,0,6,8,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step168600 : Forces 13 101 12 [1,2,0,5,11,10,9,7,0,6,8,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step168601 : Forces 13 101 12 [1,2,0,5,0,10,9,7,11,6,8,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step102762 : Forces 13 101 11 [1,2,0,5,0,10,9,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step168598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168599⟩, True.intro⟩, step168600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102763 : Forces 13 101 11 [1,2,0,5,0,0,9,7,10,6,8,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step51706 : Forces 13 101 10 [1,2,0,5,0,0,9,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step102759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102760⟩, True.intro⟩, step102761⟩, step102762⟩, True.intro⟩, True.intro⟩, step102763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51707 : Forces 13 101 10 [1,2,0,5,0,0,0,7,9,6,8,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step23165 : Forces 13 101 9 [1,2,0,5,0,0,0,7,0,6,8,4] [] Required := by
  refine splitGap ?_ step51702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51703⟩, True.intro⟩, step51704⟩, step51705⟩, step51706⟩, True.intro⟩, step51707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10714 : Forces 13 101 8 [1,2,0,5,0,0,0,7,0,6,0,4] [] Required := by
  refine splitGap ?_ step23159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23160⟩, True.intro⟩, step23161⟩, step23162⟩, step23163⟩, True.intro⟩, step23164⟩, True.intro⟩, step23165⟩, True.intro⟩
  decide +kernel

theorem step10715 : Forces 13 101 8 [1,2,0,5,0,0,0,0,7,6,0,4] [] Required := by
  refine priced 10000 [(769,p 0xc98b50c5a4caa99e39482c518828c2),(257,p 0xc98b50c5a4aa689e394824418820c2),(256,p 0xc98b50c5a49a279e314824418820c2),(256,p 0xb5ac79a294a),(513,p 0xb5ac318c)] ?_
  decide +kernel

end Pure13L101
