import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step47154 : Forces 13 101 9 [3,1,0,7,0,0,0,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step47155 : Forces 13 101 9 [3,1,8,7,0,0,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step96749 : Forces 13 101 10 [3,1,0,7,8,0,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step96750 : Forces 13 101 10 [3,1,9,7,8,0,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step96751 : Forces 13 101 10 [3,1,0,7,8,9,0,6,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96752 : Forces 13 101 10 [3,1,0,7,8,0,9,6,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step96753 : Forces 13 101 10 [3,1,0,7,8,0,0,6,9,5,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step161732 : Forces 13 101 11 [3,1,0,7,8,0,0,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step161733 : Forces 13 101 11 [3,1,10,7,8,0,0,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342871 : Forces 13 101 13 [3,1,0,7,8,10,0,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342872 : Forces 13 101 13 [3,1,12,7,8,10,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step342873 : Forces 13 101 13 [3,1,0,7,8,10,12,6,0,5,9,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step342874 : Forces 13 101 13 [3,1,0,7,8,10,0,6,12,5,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step246750 : Forces 13 101 12 [3,1,0,7,8,10,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step342871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342873⟩, True.intro⟩, step342874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161734 : Forces 13 101 11 [3,1,0,7,8,10,0,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246750
  decide +kernel

theorem step161735 : Forces 13 101 11 [3,1,0,7,8,0,10,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step161736 : Forces 13 101 11 [3,1,0,7,8,0,0,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step96754 : Forces 13 101 10 [3,1,0,7,8,0,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step161732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161733⟩, True.intro⟩, True.intro⟩, step161734⟩, step161735⟩, True.intro⟩, step161736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47156 : Forces 13 101 9 [3,1,0,7,8,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step96749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96750⟩, True.intro⟩, True.intro⟩, step96751⟩, step96752⟩, True.intro⟩, step96753⟩, True.intro⟩, step96754⟩, True.intro⟩
  decide +kernel

theorem step96755 : Forces 13 101 10 [3,1,0,7,0,8,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step96756 : Forces 13 101 10 [3,1,9,7,0,8,0,6,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step96757 : Forces 13 101 10 [3,1,0,7,9,8,0,6,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step161737 : Forces 13 101 11 [3,1,0,7,0,8,9,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161738 : Forces 13 101 11 [3,1,10,7,0,8,9,6,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step161739 : Forces 13 101 11 [3,1,0,7,10,8,9,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step161740 : Forces 13 101 11 [3,1,0,7,0,8,9,6,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step161741 : Forces 13 101 11 [3,1,0,7,0,8,9,6,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step96758 : Forces 13 101 10 [3,1,0,7,0,8,9,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step161737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161738⟩, True.intro⟩, step161739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161740⟩, True.intro⟩, step161741⟩, True.intro⟩
  decide +kernel

theorem step96759 : Forces 13 101 10 [3,1,0,7,0,8,0,6,9,5,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step161742 : Forces 13 101 11 [3,1,0,7,0,8,0,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161743 : Forces 13 101 11 [3,1,10,7,0,8,0,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342875 : Forces 13 101 13 [3,1,0,7,10,8,0,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342876 : Forces 13 101 13 [3,1,12,7,10,8,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step342877 : Forces 13 101 13 [3,1,0,7,10,8,12,6,0,5,9,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step342878 : Forces 13 101 13 [3,1,0,7,10,8,0,6,12,5,9,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step246751 : Forces 13 101 12 [3,1,0,7,10,8,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step342875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342877⟩, True.intro⟩, step342878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161744 : Forces 13 101 11 [3,1,0,7,10,8,0,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246751
  decide +kernel

theorem step161745 : Forces 13 101 11 [3,1,0,7,0,8,10,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step161746 : Forces 13 101 11 [3,1,0,7,0,8,0,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step96760 : Forces 13 101 10 [3,1,0,7,0,8,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step161742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161743⟩, True.intro⟩, step161744⟩, True.intro⟩, step161745⟩, True.intro⟩, step161746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47157 : Forces 13 101 9 [3,1,0,7,0,8,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step96755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96756⟩, True.intro⟩, step96757⟩, True.intro⟩, step96758⟩, True.intro⟩, step96759⟩, True.intro⟩, step96760⟩, True.intro⟩
  decide +kernel

theorem step96761 : Forces 13 101 10 [3,1,0,7,0,0,8,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step96762 : Forces 13 101 10 [3,1,9,7,0,0,8,6,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step161747 : Forces 13 101 11 [3,1,0,7,9,0,8,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step161748 : Forces 13 101 11 [3,1,10,7,9,0,8,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step161749 : Forces 13 101 11 [3,1,0,7,9,10,8,6,0,5,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8c98940a49c524c2c518828c2),(833,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step161750 : Forces 13 101 11 [3,1,0,7,9,0,8,6,10,5,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step246752 : Forces 13 101 12 [3,1,0,7,9,0,8,6,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step246753 : Forces 13 101 12 [3,1,11,7,9,0,8,6,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step400909 : Forces 13 101 14 [3,1,0,7,9,11,8,6,0,5,10,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step400910 : Forces 13 101 14 [3,1,13,7,9,11,8,6,0,5,10,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step400911 : Forces 13 101 14 [3,1,0,7,9,11,8,6,13,5,10,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step342879 : Forces 13 101 13 [3,1,0,7,9,11,8,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step400909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246754 : Forces 13 101 12 [3,1,0,7,9,11,8,6,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step342879
  decide +kernel

theorem step246755 : Forces 13 101 12 [3,1,0,7,9,0,8,6,11,5,10,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step161751 : Forces 13 101 11 [3,1,0,7,9,0,8,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step246752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246753⟩, True.intro⟩, True.intro⟩, step246754⟩, True.intro⟩, True.intro⟩, step246755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96763 : Forces 13 101 10 [3,1,0,7,9,0,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step161747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161748⟩, True.intro⟩, True.intro⟩, step161749⟩, True.intro⟩, True.intro⟩, step161750⟩, True.intro⟩, step161751⟩, True.intro⟩
  decide +kernel

theorem step161752 : Forces 13 101 11 [3,1,0,7,0,9,8,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step161753 : Forces 13 101 11 [3,1,10,7,0,9,8,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step161754 : Forces 13 101 11 [3,1,0,7,10,9,8,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step161755 : Forces 13 101 11 [3,1,0,7,0,9,8,6,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step161756 : Forces 13 101 11 [3,1,0,7,0,9,8,6,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step96764 : Forces 13 101 10 [3,1,0,7,0,9,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step161752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161753⟩, True.intro⟩, step161754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161755⟩, True.intro⟩, step161756⟩, True.intro⟩
  decide +kernel

theorem step96765 : Forces 13 101 10 [3,1,0,7,0,0,8,6,9,5,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step96766 : Forces 13 101 10 [3,1,0,7,0,0,8,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step47158 : Forces 13 101 9 [3,1,0,7,0,0,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step96761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96762⟩, True.intro⟩, step96763⟩, step96764⟩, True.intro⟩, True.intro⟩, step96765⟩, True.intro⟩, step96766⟩, True.intro⟩
  decide +kernel

theorem step47159 : Forces 13 101 9 [3,1,0,7,0,0,0,6,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step96767 : Forces 13 101 10 [3,1,0,7,0,0,0,6,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step96768 : Forces 13 101 10 [3,1,9,7,0,0,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step246756 : Forces 13 101 12 [3,1,0,7,9,0,0,6,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step246757 : Forces 13 101 12 [3,1,11,7,9,0,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342880 : Forces 13 101 13 [3,1,0,7,9,11,0,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342881 : Forces 13 101 13 [3,1,12,7,9,11,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430930 : Forces 13 101 15 [3,1,0,7,9,11,12,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430931 : Forces 13 101 15 [3,1,14,7,9,11,12,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430932 : Forces 13 101 15 [3,1,0,7,9,11,12,6,14,5,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step400912 : Forces 13 101 14 [3,1,0,7,9,11,12,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step430930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342882 : Forces 13 101 13 [3,1,0,7,9,11,12,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400912
  decide +kernel

theorem step342883 : Forces 13 101 13 [3,1,0,7,9,11,0,6,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step246758 : Forces 13 101 12 [3,1,0,7,9,11,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step342880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342882⟩, True.intro⟩, step342883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342884 : Forces 13 101 13 [3,1,0,7,9,0,11,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step342885 : Forces 13 101 13 [3,1,12,7,9,0,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430933 : Forces 13 101 15 [3,1,0,7,9,12,11,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430934 : Forces 13 101 15 [3,1,14,7,9,12,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430935 : Forces 13 101 15 [3,1,0,7,9,12,11,6,14,5,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step400913 : Forces 13 101 14 [3,1,0,7,9,12,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step430933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342886 : Forces 13 101 13 [3,1,0,7,9,12,11,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400913
  decide +kernel

theorem step342887 : Forces 13 101 13 [3,1,0,7,9,0,11,6,12,5,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step246759 : Forces 13 101 12 [3,1,0,7,9,0,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step342884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342885⟩, True.intro⟩, True.intro⟩, step342886⟩, True.intro⟩, True.intro⟩, step342887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246760 : Forces 13 101 12 [3,1,0,7,9,0,0,6,11,5,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161757 : Forces 13 101 11 [3,1,0,7,9,0,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step246756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246757⟩, True.intro⟩, True.intro⟩, step246758⟩, step246759⟩, True.intro⟩, step246760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96769 : Forces 13 101 10 [3,1,0,7,9,0,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161757
  decide +kernel

theorem step246761 : Forces 13 101 12 [3,1,0,7,0,9,0,6,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step246762 : Forces 13 101 12 [3,1,11,7,0,9,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342888 : Forces 13 101 13 [3,1,0,7,11,9,0,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342889 : Forces 13 101 13 [3,1,12,7,11,9,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step342890 : Forces 13 101 13 [3,1,0,7,11,9,12,6,0,5,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step342891 : Forces 13 101 13 [3,1,0,7,11,9,0,6,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step246763 : Forces 13 101 12 [3,1,0,7,11,9,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step342888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342890⟩, True.intro⟩, step342891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342892 : Forces 13 101 13 [3,1,0,7,0,9,11,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step342893 : Forces 13 101 13 [3,1,12,7,0,9,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430936 : Forces 13 101 15 [3,1,0,7,12,9,11,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430937 : Forces 13 101 15 [3,1,14,7,12,9,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430938 : Forces 13 101 15 [3,1,0,7,12,9,11,6,14,5,8,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step400914 : Forces 13 101 14 [3,1,0,7,12,9,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step430936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342894 : Forces 13 101 13 [3,1,0,7,12,9,11,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400914
  decide +kernel

theorem step342895 : Forces 13 101 13 [3,1,0,7,0,9,11,6,12,5,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step246764 : Forces 13 101 12 [3,1,0,7,0,9,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step342892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342893⟩, True.intro⟩, step342894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246765 : Forces 13 101 12 [3,1,0,7,0,9,0,6,11,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step161758 : Forces 13 101 11 [3,1,0,7,0,9,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step246761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246762⟩, True.intro⟩, step246763⟩, True.intro⟩, step246764⟩, True.intro⟩, step246765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96770 : Forces 13 101 10 [3,1,0,7,0,9,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161758
  decide +kernel

theorem step96771 : Forces 13 101 10 [3,1,0,7,0,0,9,6,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step96772 : Forces 13 101 10 [3,1,0,7,0,0,0,6,9,5,8,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step47160 : Forces 13 101 9 [3,1,0,7,0,0,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step96767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96768⟩, True.intro⟩, step96769⟩, step96770⟩, step96771⟩, True.intro⟩, step96772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20541 : Forces 13 101 8 [3,1,0,7,0,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step47154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47155⟩, True.intro⟩, step47156⟩, step47157⟩, step47158⟩, True.intro⟩, step47159⟩, True.intro⟩, step47160⟩, True.intro⟩
  decide +kernel

theorem step47161 : Forces 13 101 9 [3,1,0,0,7,0,0,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step161759 : Forces 13 101 11 [3,1,8,0,7,0,0,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step161760 : Forces 13 101 11 [3,1,8,10,7,0,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step246766 : Forces 13 101 12 [3,1,8,0,7,10,0,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step246767 : Forces 13 101 12 [3,1,8,11,7,10,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step246768 : Forces 13 101 12 [3,1,8,0,7,10,11,6,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step246769 : Forces 13 101 12 [3,1,8,0,7,10,0,6,11,5,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step246770 : Forces 13 101 12 [3,1,8,0,7,10,0,6,0,5,11,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0a90730839468c41862082902),(357,p 0xa92940839c2108),(1786,p 0x12948839c2108)] ?_
  decide +kernel

theorem step161761 : Forces 13 101 11 [3,1,8,0,7,10,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step246766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step246767⟩, True.intro⟩, True.intro⟩, step246768⟩, True.intro⟩, step246769⟩, True.intro⟩, step246770⟩, True.intro⟩
  decide +kernel

theorem step161762 : Forces 13 101 11 [3,1,8,0,7,0,10,6,0,5,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d464a4a0524e44831468a41852082902),(526,p 0x19316a2a4a503c63142108),(526,p 0xc5ac318c),(527,p 0xb5ac318c)] ?_
  decide +kernel

theorem step161763 : Forces 13 101 11 [3,1,8,0,7,0,0,6,10,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b4154c831468a41852082902)] ?_
  decide +kernel

theorem step161764 : Forces 13 101 11 [3,1,8,0,7,0,0,6,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step96773 : Forces 13 101 10 [3,1,8,0,7,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step161759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161760⟩, True.intro⟩, step161761⟩, step161762⟩, True.intro⟩, step161763⟩, True.intro⟩, step161764⟩, True.intro⟩
  decide +kernel

theorem step47162 : Forces 13 101 9 [3,1,8,0,7,0,0,6,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step96773
  decide +kernel

theorem step96774 : Forces 13 101 10 [3,1,0,8,7,0,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step96775 : Forces 13 101 10 [3,1,9,8,7,0,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step96776 : Forces 13 101 10 [3,1,0,8,7,9,0,6,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96777 : Forces 13 101 10 [3,1,0,8,7,0,9,6,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step96778 : Forces 13 101 10 [3,1,0,8,7,0,0,6,9,5,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step161765 : Forces 13 101 11 [3,1,0,8,7,0,0,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step161766 : Forces 13 101 11 [3,1,10,8,7,0,0,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342896 : Forces 13 101 13 [3,1,0,8,7,10,0,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342897 : Forces 13 101 13 [3,1,12,8,7,10,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step400915 : Forces 13 101 14 [3,1,0,8,7,10,12,6,0,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step400916 : Forces 13 101 14 [3,1,13,8,7,10,12,6,0,5,9,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step400917 : Forces 13 101 14 [3,1,0,8,7,10,12,6,13,5,9,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step342898 : Forces 13 101 13 [3,1,0,8,7,10,12,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step400915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400917⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342899 : Forces 13 101 13 [3,1,0,8,7,10,0,6,12,5,9,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step246771 : Forces 13 101 12 [3,1,0,8,7,10,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step342896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342898⟩, True.intro⟩, step342899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161767 : Forces 13 101 11 [3,1,0,8,7,10,0,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246771
  decide +kernel

theorem step161768 : Forces 13 101 11 [3,1,0,8,7,0,10,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step161769 : Forces 13 101 11 [3,1,0,8,7,0,0,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step96779 : Forces 13 101 10 [3,1,0,8,7,0,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step161765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161766⟩, True.intro⟩, True.intro⟩, step161767⟩, step161768⟩, True.intro⟩, step161769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47163 : Forces 13 101 9 [3,1,0,8,7,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step96774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96775⟩, True.intro⟩, True.intro⟩, step96776⟩, step96777⟩, True.intro⟩, step96778⟩, True.intro⟩, step96779⟩, True.intro⟩
  decide +kernel

theorem step96780 : Forces 13 101 10 [3,1,0,0,7,8,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step246772 : Forces 13 101 12 [3,1,9,0,7,8,0,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step246773 : Forces 13 101 12 [3,1,9,11,7,8,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step342900 : Forces 13 101 13 [3,1,9,0,7,8,11,6,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step342901 : Forces 13 101 13 [3,1,9,12,7,8,11,6,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step342902 : Forces 13 101 13 [3,1,9,0,7,8,11,6,12,5,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step342903 : Forces 13 101 13 [3,1,9,0,7,8,11,6,0,5,12,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step246774 : Forces 13 101 12 [3,1,9,0,7,8,11,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step342900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step342901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342902⟩, True.intro⟩, step342903⟩, True.intro⟩
  decide +kernel

theorem step246775 : Forces 13 101 12 [3,1,9,0,7,8,0,6,11,5,0,2] [] Required := by
  refine priced 10003 [(741,p 0x19316a18b48c5a0a92730839468c41862083102),(1111,p 0x325ad44473982108)] ?_
  decide +kernel

theorem step246776 : Forces 13 101 12 [3,1,9,0,7,8,0,6,0,5,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step161770 : Forces 13 101 11 [3,1,9,0,7,8,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step246772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step246773⟩, True.intro⟩, True.intro⟩, step246774⟩, True.intro⟩, step246775⟩, True.intro⟩, step246776⟩, True.intro⟩
  decide +kernel

theorem step96781 : Forces 13 101 10 [3,1,9,0,7,8,0,6,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step161770
  decide +kernel

theorem step96782 : Forces 13 101 10 [3,1,0,9,7,8,0,6,0,5,0,2] [] Required := by
  refine priced 9995 [(169,p 0x3262d464c4a0c94730939441c834618830c2),(509,p 0x3262d464c4a0a92730839441c834618830c2),(169,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step96783 : Forces 13 101 10 [3,1,0,0,7,8,9,6,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step96784 : Forces 13 101 10 [3,1,0,0,7,8,0,6,9,5,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step161771 : Forces 13 101 11 [3,1,0,0,7,8,0,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step161772 : Forces 13 101 11 [3,1,10,0,7,8,0,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step342904 : Forces 13 101 13 [3,1,0,10,7,8,0,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342905 : Forces 13 101 13 [3,1,12,10,7,8,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step400918 : Forces 13 101 14 [3,1,0,10,7,8,12,6,0,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step400919 : Forces 13 101 14 [3,1,13,10,7,8,12,6,0,5,9,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step400920 : Forces 13 101 14 [3,1,0,10,7,8,12,6,13,5,9,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step342906 : Forces 13 101 13 [3,1,0,10,7,8,12,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step400918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342907 : Forces 13 101 13 [3,1,0,10,7,8,0,6,12,5,9,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step246777 : Forces 13 101 12 [3,1,0,10,7,8,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step342904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342906⟩, True.intro⟩, step342907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161773 : Forces 13 101 11 [3,1,0,10,7,8,0,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step246777
  decide +kernel

theorem step161774 : Forces 13 101 11 [3,1,0,0,7,8,10,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step161775 : Forces 13 101 11 [3,1,0,0,7,8,0,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step96785 : Forces 13 101 10 [3,1,0,0,7,8,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step161771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161772⟩, step161773⟩, True.intro⟩, True.intro⟩, step161774⟩, True.intro⟩, step161775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47164 : Forces 13 101 9 [3,1,0,0,7,8,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step96780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96781⟩, step96782⟩, True.intro⟩, True.intro⟩, step96783⟩, True.intro⟩, step96784⟩, True.intro⟩, step96785⟩, True.intro⟩
  decide +kernel

theorem step96786 : Forces 13 101 10 [3,1,0,0,7,0,8,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step246778 : Forces 13 101 12 [3,1,9,0,7,0,8,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step246779 : Forces 13 101 12 [3,1,9,11,7,0,8,6,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step342908 : Forces 13 101 13 [3,1,9,0,7,11,8,6,0,5,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step342909 : Forces 13 101 13 [3,1,9,12,7,11,8,6,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step342910 : Forces 13 101 13 [3,1,9,0,7,11,8,6,12,5,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step342911 : Forces 13 101 13 [3,1,9,0,7,11,8,6,0,5,12,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step246780 : Forces 13 101 12 [3,1,9,0,7,11,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step342908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step342909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342910⟩, True.intro⟩, step342911⟩, True.intro⟩
  decide +kernel

theorem step246781 : Forces 13 101 12 [3,1,9,0,7,0,8,6,11,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step246782 : Forces 13 101 12 [3,1,9,0,7,0,8,6,0,5,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step161776 : Forces 13 101 11 [3,1,9,0,7,0,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step246778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step246779⟩, True.intro⟩, step246780⟩, True.intro⟩, True.intro⟩, step246781⟩, True.intro⟩, step246782⟩, True.intro⟩
  decide +kernel

theorem step96787 : Forces 13 101 10 [3,1,9,0,7,0,8,6,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step161776
  decide +kernel

theorem step161777 : Forces 13 101 11 [3,1,0,9,7,0,8,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step161778 : Forces 13 101 11 [3,1,10,9,7,0,8,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step161779 : Forces 13 101 11 [3,1,0,9,7,10,8,6,0,5,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8c98940a49c524c2c518828c2),(833,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step161780 : Forces 13 101 11 [3,1,0,9,7,0,8,6,10,5,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step246783 : Forces 13 101 12 [3,1,0,9,7,0,8,6,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step246784 : Forces 13 101 12 [3,1,11,9,7,0,8,6,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step400921 : Forces 13 101 14 [3,1,0,9,7,11,8,6,0,5,10,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step400922 : Forces 13 101 14 [3,1,13,9,7,11,8,6,0,5,10,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step400923 : Forces 13 101 14 [3,1,0,9,7,11,8,6,13,5,10,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step342912 : Forces 13 101 13 [3,1,0,9,7,11,8,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step400921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246785 : Forces 13 101 12 [3,1,0,9,7,11,8,6,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step342912
  decide +kernel

theorem step246786 : Forces 13 101 12 [3,1,0,9,7,0,8,6,11,5,10,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step161781 : Forces 13 101 11 [3,1,0,9,7,0,8,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step246783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246784⟩, True.intro⟩, True.intro⟩, step246785⟩, True.intro⟩, True.intro⟩, step246786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96788 : Forces 13 101 10 [3,1,0,9,7,0,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step161777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161778⟩, True.intro⟩, True.intro⟩, step161779⟩, True.intro⟩, True.intro⟩, step161780⟩, True.intro⟩, step161781⟩, True.intro⟩
  decide +kernel

theorem step161782 : Forces 13 101 11 [3,1,0,0,7,9,8,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step161783 : Forces 13 101 11 [3,1,10,0,7,9,8,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step161784 : Forces 13 101 11 [3,1,0,10,7,9,8,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step161785 : Forces 13 101 11 [3,1,0,0,7,9,8,6,10,5,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step161786 : Forces 13 101 11 [3,1,0,0,7,9,8,6,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step96789 : Forces 13 101 10 [3,1,0,0,7,9,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step161782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161783⟩, step161784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161785⟩, True.intro⟩, step161786⟩, True.intro⟩
  decide +kernel

theorem step96790 : Forces 13 101 10 [3,1,0,0,7,0,8,6,9,5,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step96791 : Forces 13 101 10 [3,1,0,0,7,0,8,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step47165 : Forces 13 101 9 [3,1,0,0,7,0,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step96786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96787⟩, step96788⟩, True.intro⟩, step96789⟩, True.intro⟩, True.intro⟩, step96790⟩, True.intro⟩, step96791⟩, True.intro⟩
  decide +kernel

theorem step47166 : Forces 13 101 9 [3,1,0,0,7,0,0,6,8,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step96792 : Forces 13 101 10 [3,1,0,0,7,0,0,6,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step96793 : Forces 13 101 10 [3,1,9,0,7,0,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step246787 : Forces 13 101 12 [3,1,0,9,7,0,0,6,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step246788 : Forces 13 101 12 [3,1,11,9,7,0,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342913 : Forces 13 101 13 [3,1,0,9,7,11,0,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342914 : Forces 13 101 13 [3,1,12,9,7,11,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step342915 : Forces 13 101 13 [3,1,0,9,7,11,12,6,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step342916 : Forces 13 101 13 [3,1,0,9,7,11,0,6,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step246789 : Forces 13 101 12 [3,1,0,9,7,11,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step342913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342915⟩, True.intro⟩, step342916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342917 : Forces 13 101 13 [3,1,0,9,7,0,11,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step342918 : Forces 13 101 13 [3,1,12,9,7,0,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430939 : Forces 13 101 15 [3,1,0,9,7,12,11,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430940 : Forces 13 101 15 [3,1,14,9,7,12,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430941 : Forces 13 101 15 [3,1,0,9,7,12,11,6,14,5,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step400924 : Forces 13 101 14 [3,1,0,9,7,12,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step430939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342919 : Forces 13 101 13 [3,1,0,9,7,12,11,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400924
  decide +kernel

theorem step342920 : Forces 13 101 13 [3,1,0,9,7,0,11,6,12,5,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step246790 : Forces 13 101 12 [3,1,0,9,7,0,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step342917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342918⟩, True.intro⟩, True.intro⟩, step342919⟩, True.intro⟩, True.intro⟩, step342920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246791 : Forces 13 101 12 [3,1,0,9,7,0,0,6,11,5,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step161787 : Forces 13 101 11 [3,1,0,9,7,0,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step246787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246788⟩, True.intro⟩, True.intro⟩, step246789⟩, step246790⟩, True.intro⟩, step246791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96794 : Forces 13 101 10 [3,1,0,9,7,0,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161787
  decide +kernel

theorem step246792 : Forces 13 101 12 [3,1,0,0,7,9,0,6,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step246793 : Forces 13 101 12 [3,1,11,0,7,9,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step342921 : Forces 13 101 13 [3,1,0,11,7,9,0,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step342922 : Forces 13 101 13 [3,1,12,11,7,9,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step342923 : Forces 13 101 13 [3,1,0,11,7,9,12,6,0,5,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step342924 : Forces 13 101 13 [3,1,0,11,7,9,0,6,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step246794 : Forces 13 101 12 [3,1,0,11,7,9,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step342921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342923⟩, True.intro⟩, step342924⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342925 : Forces 13 101 13 [3,1,0,0,7,9,11,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step342926 : Forces 13 101 13 [3,1,12,0,7,9,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step430942 : Forces 13 101 15 [3,1,0,12,7,9,11,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430943 : Forces 13 101 15 [3,1,14,12,7,9,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step430944 : Forces 13 101 15 [3,1,0,12,7,9,11,6,14,5,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step400925 : Forces 13 101 14 [3,1,0,12,7,9,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step430942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342927 : Forces 13 101 13 [3,1,0,12,7,9,11,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step400925
  decide +kernel

theorem step342928 : Forces 13 101 13 [3,1,0,0,7,9,11,6,12,5,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step246795 : Forces 13 101 12 [3,1,0,0,7,9,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step342925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342926⟩, step342927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246796 : Forces 13 101 12 [3,1,0,0,7,9,0,6,11,5,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step161788 : Forces 13 101 11 [3,1,0,0,7,9,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step246792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246793⟩, step246794⟩, True.intro⟩, True.intro⟩, step246795⟩, True.intro⟩, step246796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96795 : Forces 13 101 10 [3,1,0,0,7,9,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step161788
  decide +kernel

theorem step96796 : Forces 13 101 10 [3,1,0,0,7,0,9,6,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step96797 : Forces 13 101 10 [3,1,0,0,7,0,0,6,9,5,8,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step47167 : Forces 13 101 9 [3,1,0,0,7,0,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step96792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96793⟩, step96794⟩, True.intro⟩, step96795⟩, step96796⟩, True.intro⟩, step96797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20542 : Forces 13 101 8 [3,1,0,0,7,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step47161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47162⟩, step47163⟩, True.intro⟩, step47164⟩, step47165⟩, True.intro⟩, step47166⟩, True.intro⟩, step47167⟩, True.intro⟩
  decide +kernel

end Pure13L101
