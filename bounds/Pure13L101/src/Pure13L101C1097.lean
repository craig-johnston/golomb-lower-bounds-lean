import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35091 : Forces 13 101 9 [1,5,0,3,0,0,0,4,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step35092 : Forces 13 101 9 [1,5,8,3,0,0,0,4,0,7,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94941344d18a40a51852882942),(2,p 0xc98b51529282689a2948),(3,p 0xc98b51325282279a2948),(2,p 0xc98b5132528227962948)] ?_
  decide +kernel

theorem step35093 : Forces 13 101 9 [1,5,0,3,8,0,0,4,0,7,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c989415448314418834518828c2),(527,p 0x64c5a8c98941344831439882c518828c2),(526,p 0x316b1e318c)] ?_
  decide +kernel

theorem step74838 : Forces 13 101 10 [1,5,0,3,0,8,0,4,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74839 : Forces 13 101 10 [1,5,9,3,0,8,0,4,0,7,0,2] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0a9473111ca40c51862883142),(555,p 0x64c5a8a94941320e61a3148),(1389,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step74840 : Forces 13 101 10 [1,5,0,3,9,8,0,4,0,7,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step134674 : Forces 13 101 11 [1,5,0,3,0,8,9,4,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134675 : Forces 13 101 11 [1,5,10,3,0,8,9,4,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step134676 : Forces 13 101 11 [1,5,0,3,10,8,9,4,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step134677 : Forces 13 101 11 [1,5,0,3,0,8,9,4,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step134678 : Forces 13 101 11 [1,5,0,3,0,8,9,4,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step74841 : Forces 13 101 10 [1,5,0,3,0,8,9,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step134674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134675⟩, True.intro⟩, step134676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134677⟩, True.intro⟩, step134678⟩, True.intro⟩
  decide +kernel

theorem step74842 : Forces 13 101 10 [1,5,0,3,0,8,0,4,9,7,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134679 : Forces 13 101 11 [1,5,0,3,0,8,0,4,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134680 : Forces 13 101 11 [1,5,10,3,0,8,0,4,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step134681 : Forces 13 101 11 [1,5,0,3,10,8,0,4,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step134682 : Forces 13 101 11 [1,5,0,3,0,8,10,4,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step134683 : Forces 13 101 11 [1,5,0,3,0,8,0,4,10,7,9,2] [] Required := by
  refine priced 10001 [(526,p 0x1320e61e31482c418820c2),(527,p 0x1320e61e314824418820c2),(526,p 0x1320e61a314824418820c2),(1053,p 0x1ce7162948)] ?_
  decide +kernel

theorem step74843 : Forces 13 101 10 [1,5,0,3,0,8,0,4,0,7,9,2] [] Required := by
  refine splitGap ?_ step134679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134680⟩, True.intro⟩, step134681⟩, True.intro⟩, step134682⟩, True.intro⟩, step134683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35094 : Forces 13 101 9 [1,5,0,3,0,8,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step74838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74839⟩, True.intro⟩, step74840⟩, True.intro⟩, step74841⟩, True.intro⟩, step74842⟩, True.intro⟩, step74843⟩, True.intro⟩
  decide +kernel

theorem step74844 : Forces 13 101 10 [1,5,0,3,0,0,8,4,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74845 : Forces 13 101 10 [1,5,9,3,0,0,8,4,0,7,0,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step74846 : Forces 13 101 10 [1,5,0,3,9,0,8,4,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step134684 : Forces 13 101 11 [1,5,0,3,0,9,8,4,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134685 : Forces 13 101 11 [1,5,10,3,0,9,8,4,0,7,0,2] [] Required := by
  refine priced 10000 [(313,p 0x19316a2a5250292712931120a40c51852882942),(1041,p 0x19316a2a525025271a2948),(104,p 0x19316a2a52502527162948),(1042,p 0xc98b5132528162948)] ?_
  decide +kernel

theorem step134686 : Forces 13 101 11 [1,5,0,3,10,9,8,4,0,7,0,2] [] Required := by
  refine priced 9998 [(345,p 0xc98b519312818938a4984a4a34518828c2),(689,p 0x3262d45ca4a0524e2c518828c2),(173,p 0xc5ac20c6)] ?_
  decide +kernel

theorem step134687 : Forces 13 101 11 [1,5,0,3,0,9,8,4,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step134688 : Forces 13 101 11 [1,5,0,3,0,9,8,4,0,7,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step74847 : Forces 13 101 10 [1,5,0,3,0,9,8,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step134684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134685⟩, True.intro⟩, step134686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134687⟩, True.intro⟩, step134688⟩, True.intro⟩
  decide +kernel

theorem step74848 : Forces 13 101 10 [1,5,0,3,0,0,8,4,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step134689 : Forces 13 101 11 [1,5,0,3,0,0,8,4,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step134690 : Forces 13 101 11 [1,5,10,3,0,0,8,4,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step134691 : Forces 13 101 11 [1,5,0,3,10,0,8,4,0,7,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step134692 : Forces 13 101 11 [1,5,0,3,0,10,8,4,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step134693 : Forces 13 101 11 [1,5,0,3,0,0,8,4,10,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step74849 : Forces 13 101 10 [1,5,0,3,0,0,8,4,0,7,9,2] [] Required := by
  refine splitGap ?_ step134689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134690⟩, True.intro⟩, step134691⟩, step134692⟩, True.intro⟩, True.intro⟩, step134693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35095 : Forces 13 101 9 [1,5,0,3,0,0,8,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step74844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74845⟩, True.intro⟩, step74846⟩, step74847⟩, True.intro⟩, True.intro⟩, step74848⟩, True.intro⟩, step74849⟩, True.intro⟩
  decide +kernel

theorem step35096 : Forces 13 101 9 [1,5,0,3,0,0,0,4,8,7,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682689e31482c418820c2),(1,p 0x3262d431692689a314824418820c2),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step74850 : Forces 13 101 10 [1,5,0,3,0,0,0,4,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step74851 : Forces 13 101 10 [1,5,9,3,0,0,0,4,0,7,8,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step74852 : Forces 13 101 10 [1,5,0,3,9,0,0,4,0,7,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc989415448314418834618830c2),(667,p 0xc98941544831441882c518828c2)] ?_
  decide +kernel

theorem step210984 : Forces 13 101 12 [1,5,0,3,0,9,0,4,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210985 : Forces 13 101 12 [1,5,11,3,0,9,0,4,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step303578 : Forces 13 101 13 [1,5,0,3,11,9,0,4,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step303579 : Forces 13 101 13 [1,5,12,3,11,9,0,4,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step377148 : Forces 13 101 14 [1,5,0,3,11,9,12,4,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step377149 : Forces 13 101 14 [1,5,13,3,11,9,12,4,0,7,8,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step377150 : Forces 13 101 14 [1,5,0,3,11,9,12,4,13,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step303580 : Forces 13 101 13 [1,5,0,3,11,9,12,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step377148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303581 : Forces 13 101 13 [1,5,0,3,11,9,0,4,12,7,8,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step210986 : Forces 13 101 12 [1,5,0,3,11,9,0,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step303578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303580⟩, True.intro⟩, step303581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210987 : Forces 13 101 12 [1,5,0,3,0,9,11,4,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step210988 : Forces 13 101 12 [1,5,0,3,0,9,0,4,11,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step134694 : Forces 13 101 11 [1,5,0,3,0,9,0,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step210984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210985⟩, True.intro⟩, step210986⟩, True.intro⟩, step210987⟩, True.intro⟩, step210988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74853 : Forces 13 101 10 [1,5,0,3,0,9,0,4,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step134694
  decide +kernel

theorem step210989 : Forces 13 101 12 [1,5,0,3,0,0,9,4,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step210990 : Forces 13 101 12 [1,5,11,3,0,0,9,4,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step303582 : Forces 13 101 13 [1,5,0,3,11,0,9,4,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step303583 : Forces 13 101 13 [1,5,12,3,11,0,9,4,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step446641 : Forces 13 101 17 [1,5,0,3,11,12,9,4,0,7,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446642 : Forces 13 101 17 [1,5,16,3,11,12,9,4,0,7,8,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step446643 : Forces 13 101 17 [1,5,0,3,11,12,9,4,16,7,8,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step438520 : Forces 13 101 16 [1,5,0,3,11,12,9,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step446641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418272 : Forces 13 101 15 [1,5,0,3,11,12,9,4,0,7,8,2] [] Required := by
  refine advance 9 11 ?_ step438520
  decide +kernel

theorem step377151 : Forces 13 101 14 [1,5,0,3,11,12,9,4,0,7,8,2] [] Required := by
  refine advance 3 5 ?_ step418272
  decide +kernel

theorem step303584 : Forces 13 101 13 [1,5,0,3,11,12,9,4,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step377151
  decide +kernel

theorem step303585 : Forces 13 101 13 [1,5,0,3,11,0,9,4,12,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step210991 : Forces 13 101 12 [1,5,0,3,11,0,9,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step303582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303583⟩, True.intro⟩, True.intro⟩, step303584⟩, True.intro⟩, True.intro⟩, step303585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303586 : Forces 13 101 13 [1,5,0,3,0,11,9,4,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303587 : Forces 13 101 13 [1,5,12,3,0,11,9,4,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step303588 : Forces 13 101 13 [1,5,0,3,12,11,9,4,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step303589 : Forces 13 101 13 [1,5,0,3,0,11,9,4,12,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step210992 : Forces 13 101 12 [1,5,0,3,0,11,9,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step303586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303587⟩, True.intro⟩, step303588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210993 : Forces 13 101 12 [1,5,0,3,0,0,9,4,11,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step134695 : Forces 13 101 11 [1,5,0,3,0,0,9,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step210989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210990⟩, True.intro⟩, step210991⟩, step210992⟩, True.intro⟩, True.intro⟩, step210993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74854 : Forces 13 101 10 [1,5,0,3,0,0,9,4,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step134695
  decide +kernel

theorem step74855 : Forces 13 101 10 [1,5,0,3,0,0,0,4,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step35097 : Forces 13 101 9 [1,5,0,3,0,0,0,4,0,7,8,2] [] Required := by
  refine splitGap ?_ step74850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74851⟩, True.intro⟩, step74852⟩, step74853⟩, step74854⟩, True.intro⟩, step74855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15656 : Forces 13 101 8 [1,5,0,3,0,0,0,4,0,7,0,2] [] Required := by
  refine splitGap ?_ step35091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35092⟩, True.intro⟩, step35093⟩, step35094⟩, step35095⟩, True.intro⟩, step35096⟩, True.intro⟩, step35097⟩, True.intro⟩
  decide +kernel

theorem step35098 : Forces 13 101 9 [1,5,0,3,0,0,0,4,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step35099 : Forces 13 101 9 [1,5,8,3,0,0,0,4,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step35100 : Forces 13 101 9 [1,5,0,3,8,0,0,4,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x32c989415448314418834518828c2)] ?_
  decide +kernel

theorem step134696 : Forces 13 101 11 [1,5,0,3,0,8,0,4,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134697 : Forces 13 101 11 [1,5,10,3,0,8,0,4,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step134698 : Forces 13 101 11 [1,5,0,3,10,8,0,4,0,0,7,2] [] Required := by
  refine priced 9999 [(727,p 0x1964c4a0a92730839441c834618830c2),(182,p 0x1964c4a0a92730839441c82c418820c2)] ?_
  decide +kernel

theorem step210994 : Forces 13 101 12 [1,5,0,3,0,8,10,4,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210995 : Forces 13 101 12 [1,5,11,3,0,8,10,4,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step210996 : Forces 13 101 12 [1,5,0,3,11,8,10,4,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step303590 : Forces 13 101 13 [1,5,0,3,0,8,10,4,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303591 : Forces 13 101 13 [1,5,12,3,0,8,10,4,11,0,7,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step303592 : Forces 13 101 13 [1,5,0,3,12,8,10,4,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step303593 : Forces 13 101 13 [1,5,0,3,0,8,10,4,11,12,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step210997 : Forces 13 101 12 [1,5,0,3,0,8,10,4,11,0,7,2] [] Required := by
  refine splitGap ?_ step303590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303591⟩, True.intro⟩, step303592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210998 : Forces 13 101 12 [1,5,0,3,0,8,10,4,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step134699 : Forces 13 101 11 [1,5,0,3,0,8,10,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step210994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210995⟩, True.intro⟩, step210996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210997⟩, step210998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210999 : Forces 13 101 12 [1,5,0,3,0,8,0,4,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211000 : Forces 13 101 12 [1,5,11,3,0,8,0,4,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step211001 : Forces 13 101 12 [1,5,0,3,11,8,0,4,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step303594 : Forces 13 101 13 [1,5,0,3,0,8,11,4,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303595 : Forces 13 101 13 [1,5,12,3,0,8,11,4,10,0,7,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step303596 : Forces 13 101 13 [1,5,0,3,12,8,11,4,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step303597 : Forces 13 101 13 [1,5,0,3,0,8,11,4,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step211002 : Forces 13 101 12 [1,5,0,3,0,8,11,4,10,0,7,2] [] Required := by
  refine splitGap ?_ step303594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303595⟩, True.intro⟩, step303596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303598 : Forces 13 101 13 [1,5,0,3,0,8,0,4,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303599 : Forces 13 101 13 [1,5,12,3,0,8,0,4,10,11,7,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step303600 : Forces 13 101 13 [1,5,0,3,12,8,0,4,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step303601 : Forces 13 101 13 [1,5,0,3,0,8,12,4,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step211003 : Forces 13 101 12 [1,5,0,3,0,8,0,4,10,11,7,2] [] Required := by
  refine splitGap ?_ step303598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303599⟩, True.intro⟩, step303600⟩, True.intro⟩, step303601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134700 : Forces 13 101 11 [1,5,0,3,0,8,0,4,10,0,7,2] [] Required := by
  refine splitGap ?_ step210999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211000⟩, True.intro⟩, step211001⟩, True.intro⟩, step211002⟩, True.intro⟩, True.intro⟩, step211003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211004 : Forces 13 101 12 [1,5,0,3,0,8,0,4,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211005 : Forces 13 101 12 [1,5,11,3,0,8,0,4,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step211006 : Forces 13 101 12 [1,5,0,3,11,8,0,4,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step211007 : Forces 13 101 12 [1,5,0,3,0,8,11,4,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step303602 : Forces 13 101 13 [1,5,0,3,0,8,0,4,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303603 : Forces 13 101 13 [1,5,12,3,0,8,0,4,11,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step303604 : Forces 13 101 13 [1,5,0,3,12,8,0,4,11,10,7,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step303605 : Forces 13 101 13 [1,5,0,3,0,8,12,4,11,10,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step211008 : Forces 13 101 12 [1,5,0,3,0,8,0,4,11,10,7,2] [] Required := by
  refine splitGap ?_ step303602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303603⟩, True.intro⟩, step303604⟩, True.intro⟩, step303605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134701 : Forces 13 101 11 [1,5,0,3,0,8,0,4,0,10,7,2] [] Required := by
  refine splitGap ?_ step211004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211005⟩, True.intro⟩, step211006⟩, True.intro⟩, step211007⟩, True.intro⟩, step211008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74856 : Forces 13 101 10 [1,5,0,3,0,8,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step134696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134697⟩, True.intro⟩, step134698⟩, True.intro⟩, step134699⟩, True.intro⟩, step134700⟩, step134701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35101 : Forces 13 101 9 [1,5,0,3,0,8,0,4,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74856
  decide +kernel

theorem step134702 : Forces 13 101 11 [1,5,0,3,0,0,8,4,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step134703 : Forces 13 101 11 [1,5,10,3,0,0,8,4,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x32992940949c89a2948),(1,p 0x5494a4294a)] ?_
  decide +kernel

theorem step211009 : Forces 13 101 12 [1,5,0,3,10,0,8,4,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step211010 : Forces 13 101 12 [1,5,11,3,10,0,8,4,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step211011 : Forces 13 101 12 [1,5,0,3,10,11,8,4,0,0,7,2] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x32c94940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step211012 : Forces 13 101 12 [1,5,0,3,10,0,8,4,11,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831441882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step418273 : Forces 13 101 15 [1,5,0,3,10,0,8,4,0,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step418274 : Forces 13 101 15 [1,5,14,3,10,0,8,4,0,11,7,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step438521 : Forces 13 101 16 [1,5,0,3,10,14,8,4,0,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438522 : Forces 13 101 16 [1,5,15,3,10,14,8,4,0,11,7,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step438523 : Forces 13 101 16 [1,5,0,3,10,14,8,4,15,11,7,2] [] Required := by
  refine collision 3 7 8 12 35 ?_
  decide +kernel

theorem step418275 : Forces 13 101 15 [1,5,0,3,10,14,8,4,0,11,7,2] [] Required := by
  refine splitGap ?_ step438521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418276 : Forces 13 101 15 [1,5,0,3,10,0,8,4,14,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step377152 : Forces 13 101 14 [1,5,0,3,10,0,8,4,0,11,7,2] [] Required := by
  refine splitGap ?_ step418273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418274⟩, True.intro⟩, True.intro⟩, step418275⟩, True.intro⟩, True.intro⟩, step418276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303606 : Forces 13 101 13 [1,5,0,3,10,0,8,4,0,11,7,2] [] Required := by
  refine advance 3 5 ?_ step377152
  decide +kernel

theorem step211013 : Forces 13 101 12 [1,5,0,3,10,0,8,4,0,11,7,2] [] Required := by
  refine advance 6 8 ?_ step303606
  decide +kernel

theorem step134704 : Forces 13 101 11 [1,5,0,3,10,0,8,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step211009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211010⟩, True.intro⟩, True.intro⟩, step211011⟩, True.intro⟩, True.intro⟩, step211012⟩, step211013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211014 : Forces 13 101 12 [1,5,0,3,0,10,8,4,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211015 : Forces 13 101 12 [1,5,11,3,0,10,8,4,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a04a4e2c52902946)] ?_
  decide +kernel

theorem step211016 : Forces 13 101 12 [1,5,0,3,11,10,8,4,0,0,7,2] [] Required := by
  refine priced 10003 [(769,p 0x32c98940a49c4a4c34518828c2),(257,p 0x195ca4a04a4e2c518828c2),(769,p 0x5294)] ?_
  decide +kernel

theorem step377153 : Forces 13 101 14 [1,5,0,3,0,10,8,4,11,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377154 : Forces 13 101 14 [1,5,13,3,0,10,8,4,11,0,7,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step377155 : Forces 13 101 14 [1,5,0,3,13,10,8,4,11,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step377156 : Forces 13 101 14 [1,5,0,3,0,10,8,4,11,13,7,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step303607 : Forces 13 101 13 [1,5,0,3,0,10,8,4,11,0,7,2] [] Required := by
  refine splitGap ?_ step377153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377154⟩, True.intro⟩, step377155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211017 : Forces 13 101 12 [1,5,0,3,0,10,8,4,11,0,7,2] [] Required := by
  refine advance 6 8 ?_ step303607
  decide +kernel

theorem step211018 : Forces 13 101 12 [1,5,0,3,0,10,8,4,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step134705 : Forces 13 101 11 [1,5,0,3,0,10,8,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step211014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211015⟩, True.intro⟩, step211016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211017⟩, step211018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211019 : Forces 13 101 12 [1,5,0,3,0,0,8,4,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211020 : Forces 13 101 12 [1,5,11,3,0,0,8,4,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step211021 : Forces 13 101 12 [1,5,0,3,11,0,8,4,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step377157 : Forces 13 101 14 [1,5,0,3,0,11,8,4,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377158 : Forces 13 101 14 [1,5,13,3,0,11,8,4,10,0,7,2] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step377159 : Forces 13 101 14 [1,5,0,3,13,11,8,4,10,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step377160 : Forces 13 101 14 [1,5,0,3,0,11,8,4,10,13,7,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step303608 : Forces 13 101 13 [1,5,0,3,0,11,8,4,10,0,7,2] [] Required := by
  refine splitGap ?_ step377157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377158⟩, True.intro⟩, step377159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211022 : Forces 13 101 12 [1,5,0,3,0,11,8,4,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step303608
  decide +kernel

theorem step211023 : Forces 13 101 12 [1,5,0,3,0,0,8,4,10,11,7,2] [] Required := by
  refine priced 100 [(4,p 0xaa2414834518828c2),(4,p 0x9a241482c518828c2),(4,p 0x896294824418820c2)] ?_
  decide +kernel

theorem step134706 : Forces 13 101 11 [1,5,0,3,0,0,8,4,10,0,7,2] [] Required := by
  refine splitGap ?_ step211019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211020⟩, True.intro⟩, step211021⟩, step211022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211024 : Forces 13 101 12 [1,5,0,3,0,0,8,4,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step211025 : Forces 13 101 12 [1,5,11,3,0,0,8,4,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step377161 : Forces 13 101 14 [1,5,0,3,11,0,8,4,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step377162 : Forces 13 101 14 [1,5,13,3,11,0,8,4,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step438524 : Forces 13 101 16 [1,5,0,3,11,13,8,4,0,10,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438525 : Forces 13 101 16 [1,5,15,3,11,13,8,4,0,10,7,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step438526 : Forces 13 101 16 [1,5,0,3,11,13,8,4,15,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step418277 : Forces 13 101 15 [1,5,0,3,11,13,8,4,0,10,7,2] [] Required := by
  refine splitGap ?_ step438524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377163 : Forces 13 101 14 [1,5,0,3,11,13,8,4,0,10,7,2] [] Required := by
  refine advance 3 5 ?_ step418277
  decide +kernel

theorem step377164 : Forces 13 101 14 [1,5,0,3,11,0,8,4,13,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step303609 : Forces 13 101 13 [1,5,0,3,11,0,8,4,0,10,7,2] [] Required := by
  refine splitGap ?_ step377161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377162⟩, True.intro⟩, True.intro⟩, step377163⟩, True.intro⟩, True.intro⟩, step377164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211026 : Forces 13 101 12 [1,5,0,3,11,0,8,4,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step303609
  decide +kernel

theorem step211027 : Forces 13 101 12 [1,5,0,3,0,11,8,4,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step211028 : Forces 13 101 12 [1,5,0,3,0,0,8,4,11,10,7,2] [] Required := by
  refine priced 100 [(4,p 0xaa2414834518828c2),(4,p 0x9a241482c518828c2),(4,p 0x896294824418820c2)] ?_
  decide +kernel

theorem step134707 : Forces 13 101 11 [1,5,0,3,0,0,8,4,0,10,7,2] [] Required := by
  refine splitGap ?_ step211024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211025⟩, True.intro⟩, step211026⟩, step211027⟩, True.intro⟩, True.intro⟩, step211028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74857 : Forces 13 101 10 [1,5,0,3,0,0,8,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step134702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134703⟩, True.intro⟩, step134704⟩, step134705⟩, True.intro⟩, True.intro⟩, step134706⟩, step134707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35102 : Forces 13 101 9 [1,5,0,3,0,0,8,4,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74857
  decide +kernel

theorem step134708 : Forces 13 101 11 [1,5,0,3,0,0,0,4,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step134709 : Forces 13 101 11 [1,5,10,3,0,0,0,4,8,0,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x192949226962948),(3333,p 0x294a226962948)] ?_
  decide +kernel

theorem step134710 : Forces 13 101 11 [1,5,0,3,10,0,0,4,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step211029 : Forces 13 101 12 [1,5,0,3,0,10,0,4,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211030 : Forces 13 101 12 [1,5,11,3,0,10,0,4,8,0,7,2] [] Required := by
  refine priced 5 [(1,p 0x32529229482641cc3462902946)] ?_
  decide +kernel

theorem step211031 : Forces 13 101 12 [1,5,0,3,11,10,0,4,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step377165 : Forces 13 101 14 [1,5,0,3,0,10,11,4,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377166 : Forces 13 101 14 [1,5,13,3,0,10,11,4,8,0,7,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step377167 : Forces 13 101 14 [1,5,0,3,13,10,11,4,8,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step377168 : Forces 13 101 14 [1,5,0,3,0,10,11,4,8,13,7,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step303610 : Forces 13 101 13 [1,5,0,3,0,10,11,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step377165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377166⟩, True.intro⟩, step377167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211032 : Forces 13 101 12 [1,5,0,3,0,10,11,4,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step303610
  decide +kernel

theorem step211033 : Forces 13 101 12 [1,5,0,3,0,10,0,4,8,11,7,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step134711 : Forces 13 101 11 [1,5,0,3,0,10,0,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step211029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211030⟩, True.intro⟩, step211031⟩, True.intro⟩, step211032⟩, True.intro⟩, True.intro⟩, step211033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211034 : Forces 13 101 12 [1,5,0,3,0,0,10,4,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211035 : Forces 13 101 12 [1,5,11,3,0,0,10,4,8,0,7,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step211036 : Forces 13 101 12 [1,5,0,3,11,0,10,4,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step377169 : Forces 13 101 14 [1,5,0,3,0,11,10,4,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377170 : Forces 13 101 14 [1,5,13,3,0,11,10,4,8,0,7,2] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step377171 : Forces 13 101 14 [1,5,0,3,13,11,10,4,8,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step377172 : Forces 13 101 14 [1,5,0,3,0,11,10,4,8,13,7,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step303611 : Forces 13 101 13 [1,5,0,3,0,11,10,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step377169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377170⟩, True.intro⟩, step377171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211037 : Forces 13 101 12 [1,5,0,3,0,11,10,4,8,0,7,2] [] Required := by
  refine advance 7 9 ?_ step303611
  decide +kernel

theorem step211038 : Forces 13 101 12 [1,5,0,3,0,0,10,4,8,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step134712 : Forces 13 101 11 [1,5,0,3,0,0,10,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step211034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211035⟩, True.intro⟩, step211036⟩, step211037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134713 : Forces 13 101 11 [1,5,0,3,0,0,0,4,8,10,7,2] [] Required := by
  refine priced 10001 [(526,p 0x2689e31482c418820c2),(527,p 0x2689e314824418820c2),(526,p 0x2689a314824418820c2),(1053,p 0x1e6962948)] ?_
  decide +kernel

theorem step74858 : Forces 13 101 10 [1,5,0,3,0,0,0,4,8,0,7,2] [] Required := by
  refine splitGap ?_ step134708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134709⟩, True.intro⟩, step134710⟩, step134711⟩, step134712⟩, True.intro⟩, True.intro⟩, step134713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35103 : Forces 13 101 9 [1,5,0,3,0,0,0,4,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74858
  decide +kernel

theorem step134714 : Forces 13 101 11 [1,5,0,3,0,0,0,4,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step134715 : Forces 13 101 11 [1,5,10,3,0,0,0,4,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step211039 : Forces 13 101 12 [1,5,0,3,10,0,0,4,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step211040 : Forces 13 101 12 [1,5,11,3,10,0,0,4,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step303612 : Forces 13 101 13 [1,5,0,3,10,11,0,4,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step303613 : Forces 13 101 13 [1,5,12,3,10,11,0,4,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step418278 : Forces 13 101 15 [1,5,0,3,10,11,12,4,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418279 : Forces 13 101 15 [1,5,14,3,10,11,12,4,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418280 : Forces 13 101 15 [1,5,0,3,10,11,12,4,14,8,7,2] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step377173 : Forces 13 101 14 [1,5,0,3,10,11,12,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step418278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303614 : Forces 13 101 13 [1,5,0,3,10,11,12,4,0,8,7,2] [] Required := by
  refine advance 3 5 ?_ step377173
  decide +kernel

theorem step303615 : Forces 13 101 13 [1,5,0,3,10,11,0,4,12,8,7,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step211041 : Forces 13 101 12 [1,5,0,3,10,11,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step303612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303614⟩, True.intro⟩, step303615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211042 : Forces 13 101 12 [1,5,0,3,10,0,11,4,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step211043 : Forces 13 101 12 [1,5,0,3,10,0,0,4,11,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step134716 : Forces 13 101 11 [1,5,0,3,10,0,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step211039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211040⟩, True.intro⟩, True.intro⟩, step211041⟩, step211042⟩, True.intro⟩, step211043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211044 : Forces 13 101 12 [1,5,0,3,0,10,0,4,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211045 : Forces 13 101 12 [1,5,11,3,0,10,0,4,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step303616 : Forces 13 101 13 [1,5,0,3,11,10,0,4,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step303617 : Forces 13 101 13 [1,5,12,3,11,10,0,4,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step377174 : Forces 13 101 14 [1,5,0,3,11,10,12,4,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step377175 : Forces 13 101 14 [1,5,13,3,11,10,12,4,0,8,7,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step377176 : Forces 13 101 14 [1,5,0,3,11,10,12,4,13,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step303618 : Forces 13 101 13 [1,5,0,3,11,10,12,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step377174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377175⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303619 : Forces 13 101 13 [1,5,0,3,11,10,0,4,12,8,7,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step211046 : Forces 13 101 12 [1,5,0,3,11,10,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step303616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303618⟩, True.intro⟩, step303619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211047 : Forces 13 101 12 [1,5,0,3,0,10,11,4,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step211048 : Forces 13 101 12 [1,5,0,3,0,10,0,4,11,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step134717 : Forces 13 101 11 [1,5,0,3,0,10,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step211044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211045⟩, True.intro⟩, step211046⟩, True.intro⟩, step211047⟩, True.intro⟩, step211048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211049 : Forces 13 101 12 [1,5,0,3,0,0,10,4,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step211050 : Forces 13 101 12 [1,5,11,3,0,0,10,4,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step211051 : Forces 13 101 12 [1,5,0,3,11,0,10,4,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step303620 : Forces 13 101 13 [1,5,0,3,0,11,10,4,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303621 : Forces 13 101 13 [1,5,12,3,0,11,10,4,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step303622 : Forces 13 101 13 [1,5,0,3,12,11,10,4,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step303623 : Forces 13 101 13 [1,5,0,3,0,11,10,4,12,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step211052 : Forces 13 101 12 [1,5,0,3,0,11,10,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step303620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303621⟩, True.intro⟩, step303622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211053 : Forces 13 101 12 [1,5,0,3,0,0,10,4,11,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step134718 : Forces 13 101 11 [1,5,0,3,0,0,10,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step211049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211050⟩, True.intro⟩, step211051⟩, step211052⟩, True.intro⟩, True.intro⟩, step211053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134719 : Forces 13 101 11 [1,5,0,3,0,0,0,4,10,8,7,2] [] Required := by
  refine priced 10001 [(526,p 0x2689e31482c418820c2),(527,p 0x2689e314824418820c2),(526,p 0x2689a314824418820c2),(1053,p 0x1e6962948)] ?_
  decide +kernel

theorem step74859 : Forces 13 101 10 [1,5,0,3,0,0,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step134714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134715⟩, True.intro⟩, step134716⟩, step134717⟩, step134718⟩, True.intro⟩, step134719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35104 : Forces 13 101 9 [1,5,0,3,0,0,0,4,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step74859
  decide +kernel

theorem step15657 : Forces 13 101 8 [1,5,0,3,0,0,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step35098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35099⟩, True.intro⟩, step35100⟩, step35101⟩, step35102⟩, True.intro⟩, step35103⟩, step35104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2881 : Forces 13 101 6 [1,0,5,3,0,0,0,4,0,0,0,2] [] Required := by
  refine priced 10004 [(31,p 0x19659312832ca2414820a3162882),(62,p 0x196593128329a2394818a3162882),(308,p 0x1965931282689e314818a3122082),(772,p 0x1965529282689e314814a3122082),(308,p 0x1965529282689a314814a3122082),(62,p 0x1965525282689a294814a3122082),(31,p 0x1965525282289a294814a3122082),(62,p 0x19655252822896294814a3122082)] ?_
  decide +kernel

theorem step2882 : Forces 13 101 6 [1,0,0,3,5,0,0,4,0,0,0,2] [] Required := by
  refine priced 10004 [(323,p 0x1965931282e990628831079a3082),(322,p 0x1965931282a89062883105962882),(323,p 0x1965931282689062873105962882)] ?_
  decide +kernel

end Pure13L101
