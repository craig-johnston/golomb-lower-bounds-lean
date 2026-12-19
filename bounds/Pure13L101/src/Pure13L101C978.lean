import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33564 : Forces 13 101 9 [1,3,0,7,0,0,0,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step33565 : Forces 13 101 9 [1,3,8,7,0,0,0,6,0,5,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94941344d18a40a51852882942),(2,p 0xc98b51529282689a2948),(3,p 0xc98b51325282279a2948),(2,p 0xc98b5132528227962948)] ?_
  decide +kernel

theorem step72242 : Forces 13 101 10 [1,3,0,7,8,0,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step72243 : Forces 13 101 10 [1,3,9,7,8,0,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step130936 : Forces 13 101 11 [1,3,0,7,8,9,0,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130937 : Forces 13 101 11 [1,3,10,7,8,9,0,6,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step205821 : Forces 13 101 12 [1,3,0,7,8,9,10,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205822 : Forces 13 101 12 [1,3,11,7,8,9,10,6,0,5,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step205823 : Forces 13 101 12 [1,3,0,7,8,9,10,6,11,5,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step205824 : Forces 13 101 12 [1,3,0,7,8,9,10,6,0,5,11,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step130938 : Forces 13 101 11 [1,3,0,7,8,9,10,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step205821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205823⟩, True.intro⟩, step205824⟩, True.intro⟩
  decide +kernel

theorem step130939 : Forces 13 101 11 [1,3,0,7,8,9,0,6,10,5,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step130940 : Forces 13 101 11 [1,3,0,7,8,9,0,6,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72244 : Forces 13 101 10 [1,3,0,7,8,9,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step130936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130938⟩, True.intro⟩, step130939⟩, True.intro⟩, step130940⟩, True.intro⟩
  decide +kernel

theorem step72245 : Forces 13 101 10 [1,3,0,7,8,0,9,6,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step72246 : Forces 13 101 10 [1,3,0,7,8,0,0,6,9,5,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step130941 : Forces 13 101 11 [1,3,0,7,8,0,0,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step130942 : Forces 13 101 11 [1,3,10,7,8,0,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296700 : Forces 13 101 13 [1,3,0,7,8,10,0,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296701 : Forces 13 101 13 [1,3,12,7,8,10,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296702 : Forces 13 101 13 [1,3,0,7,8,10,12,6,0,5,9,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step296703 : Forces 13 101 13 [1,3,0,7,8,10,0,6,12,5,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step205825 : Forces 13 101 12 [1,3,0,7,8,10,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step296700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296702⟩, True.intro⟩, step296703⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130943 : Forces 13 101 11 [1,3,0,7,8,10,0,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205825
  decide +kernel

theorem step130944 : Forces 13 101 11 [1,3,0,7,8,0,10,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step130945 : Forces 13 101 11 [1,3,0,7,8,0,0,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step72247 : Forces 13 101 10 [1,3,0,7,8,0,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step130941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130942⟩, True.intro⟩, True.intro⟩, step130943⟩, step130944⟩, True.intro⟩, step130945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33566 : Forces 13 101 9 [1,3,0,7,8,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72243⟩, True.intro⟩, True.intro⟩, step72244⟩, step72245⟩, True.intro⟩, step72246⟩, True.intro⟩, step72247⟩, True.intro⟩
  decide +kernel

theorem step72248 : Forces 13 101 10 [1,3,0,7,0,8,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step72249 : Forces 13 101 10 [1,3,9,7,0,8,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step130946 : Forces 13 101 11 [1,3,0,7,9,8,0,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130947 : Forces 13 101 11 [1,3,10,7,9,8,0,6,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step130948 : Forces 13 101 11 [1,3,0,7,9,8,10,6,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step130949 : Forces 13 101 11 [1,3,0,7,9,8,0,6,10,5,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step130950 : Forces 13 101 11 [1,3,0,7,9,8,0,6,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72250 : Forces 13 101 10 [1,3,0,7,9,8,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step130946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130948⟩, True.intro⟩, step130949⟩, True.intro⟩, step130950⟩, True.intro⟩
  decide +kernel

theorem step130951 : Forces 13 101 11 [1,3,0,7,0,8,9,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130952 : Forces 13 101 11 [1,3,10,7,0,8,9,6,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step130953 : Forces 13 101 11 [1,3,0,7,10,8,9,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step130954 : Forces 13 101 11 [1,3,0,7,0,8,9,6,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step130955 : Forces 13 101 11 [1,3,0,7,0,8,9,6,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step72251 : Forces 13 101 10 [1,3,0,7,0,8,9,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step130951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130952⟩, True.intro⟩, step130953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130954⟩, True.intro⟩, step130955⟩, True.intro⟩
  decide +kernel

theorem step72252 : Forces 13 101 10 [1,3,0,7,0,8,0,6,9,5,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step130956 : Forces 13 101 11 [1,3,0,7,0,8,0,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step130957 : Forces 13 101 11 [1,3,10,7,0,8,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296704 : Forces 13 101 13 [1,3,0,7,10,8,0,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296705 : Forces 13 101 13 [1,3,12,7,10,8,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296706 : Forces 13 101 13 [1,3,0,7,10,8,12,6,0,5,9,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step296707 : Forces 13 101 13 [1,3,0,7,10,8,0,6,12,5,9,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step205826 : Forces 13 101 12 [1,3,0,7,10,8,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step296704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296706⟩, True.intro⟩, step296707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130958 : Forces 13 101 11 [1,3,0,7,10,8,0,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205826
  decide +kernel

theorem step130959 : Forces 13 101 11 [1,3,0,7,0,8,10,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step130960 : Forces 13 101 11 [1,3,0,7,0,8,0,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step72253 : Forces 13 101 10 [1,3,0,7,0,8,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step130956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130957⟩, True.intro⟩, step130958⟩, True.intro⟩, step130959⟩, True.intro⟩, step130960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33567 : Forces 13 101 9 [1,3,0,7,0,8,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72249⟩, True.intro⟩, step72250⟩, True.intro⟩, step72251⟩, True.intro⟩, step72252⟩, True.intro⟩, step72253⟩, True.intro⟩
  decide +kernel

theorem step72254 : Forces 13 101 10 [1,3,0,7,0,0,8,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step72255 : Forces 13 101 10 [1,3,9,7,0,0,8,6,0,5,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464a4a0524e4cf18a40a51852882942),(238,p 0x64c5a8a94940949c89a2948),(1191,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step130961 : Forces 13 101 11 [1,3,0,7,9,0,8,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130962 : Forces 13 101 11 [1,3,10,7,9,0,8,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step205827 : Forces 13 101 12 [1,3,0,7,9,10,8,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205828 : Forces 13 101 12 [1,3,11,7,9,10,8,6,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step205829 : Forces 13 101 12 [1,3,0,7,9,10,8,6,11,5,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step205830 : Forces 13 101 12 [1,3,0,7,9,10,8,6,0,5,11,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step130963 : Forces 13 101 11 [1,3,0,7,9,10,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step205827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205829⟩, True.intro⟩, step205830⟩, True.intro⟩
  decide +kernel

theorem step130964 : Forces 13 101 11 [1,3,0,7,9,0,8,6,10,5,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step205831 : Forces 13 101 12 [1,3,0,7,9,0,8,6,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step205832 : Forces 13 101 12 [1,3,11,7,9,0,8,6,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step373990 : Forces 13 101 14 [1,3,0,7,9,11,8,6,0,5,10,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step373991 : Forces 13 101 14 [1,3,13,7,9,11,8,6,0,5,10,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step373992 : Forces 13 101 14 [1,3,0,7,9,11,8,6,13,5,10,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step296708 : Forces 13 101 13 [1,3,0,7,9,11,8,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step373990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205833 : Forces 13 101 12 [1,3,0,7,9,11,8,6,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step296708
  decide +kernel

theorem step205834 : Forces 13 101 12 [1,3,0,7,9,0,8,6,11,5,10,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step130965 : Forces 13 101 11 [1,3,0,7,9,0,8,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step205831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205832⟩, True.intro⟩, True.intro⟩, step205833⟩, True.intro⟩, True.intro⟩, step205834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72256 : Forces 13 101 10 [1,3,0,7,9,0,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step130961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130962⟩, True.intro⟩, True.intro⟩, step130963⟩, True.intro⟩, True.intro⟩, step130964⟩, True.intro⟩, step130965⟩, True.intro⟩
  decide +kernel

theorem step130966 : Forces 13 101 11 [1,3,0,7,0,9,8,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130967 : Forces 13 101 11 [1,3,10,7,0,9,8,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step130968 : Forces 13 101 11 [1,3,0,7,10,9,8,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step130969 : Forces 13 101 11 [1,3,0,7,0,9,8,6,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step130970 : Forces 13 101 11 [1,3,0,7,0,9,8,6,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step72257 : Forces 13 101 10 [1,3,0,7,0,9,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step130966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130967⟩, True.intro⟩, step130968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130969⟩, True.intro⟩, step130970⟩, True.intro⟩
  decide +kernel

theorem step72258 : Forces 13 101 10 [1,3,0,7,0,0,8,6,9,5,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step72259 : Forces 13 101 10 [1,3,0,7,0,0,8,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step33568 : Forces 13 101 9 [1,3,0,7,0,0,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72255⟩, True.intro⟩, step72256⟩, step72257⟩, True.intro⟩, True.intro⟩, step72258⟩, True.intro⟩, step72259⟩, True.intro⟩
  decide +kernel

theorem step33569 : Forces 13 101 9 [1,3,0,7,0,0,0,6,8,5,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step72260 : Forces 13 101 10 [1,3,0,7,0,0,0,6,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step72261 : Forces 13 101 10 [1,3,9,7,0,0,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step205835 : Forces 13 101 12 [1,3,0,7,9,0,0,6,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step205836 : Forces 13 101 12 [1,3,11,7,9,0,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296709 : Forces 13 101 13 [1,3,0,7,9,11,0,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296710 : Forces 13 101 13 [1,3,12,7,9,11,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416492 : Forces 13 101 15 [1,3,0,7,9,11,12,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416493 : Forces 13 101 15 [1,3,14,7,9,11,12,6,0,5,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step416494 : Forces 13 101 15 [1,3,0,7,9,11,12,6,14,5,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step373993 : Forces 13 101 14 [1,3,0,7,9,11,12,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step416492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296711 : Forces 13 101 13 [1,3,0,7,9,11,12,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373993
  decide +kernel

theorem step296712 : Forces 13 101 13 [1,3,0,7,9,11,0,6,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step205837 : Forces 13 101 12 [1,3,0,7,9,11,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step296709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296711⟩, True.intro⟩, step296712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296713 : Forces 13 101 13 [1,3,0,7,9,0,11,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296714 : Forces 13 101 13 [1,3,12,7,9,0,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416495 : Forces 13 101 15 [1,3,0,7,9,12,11,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416496 : Forces 13 101 15 [1,3,14,7,9,12,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step416497 : Forces 13 101 15 [1,3,0,7,9,12,11,6,14,5,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step373994 : Forces 13 101 14 [1,3,0,7,9,12,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step416495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296715 : Forces 13 101 13 [1,3,0,7,9,12,11,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373994
  decide +kernel

theorem step296716 : Forces 13 101 13 [1,3,0,7,9,0,11,6,12,5,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step205838 : Forces 13 101 12 [1,3,0,7,9,0,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step296713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296714⟩, True.intro⟩, True.intro⟩, step296715⟩, True.intro⟩, True.intro⟩, step296716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205839 : Forces 13 101 12 [1,3,0,7,9,0,0,6,11,5,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step130971 : Forces 13 101 11 [1,3,0,7,9,0,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step205835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205836⟩, True.intro⟩, True.intro⟩, step205837⟩, step205838⟩, True.intro⟩, step205839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72262 : Forces 13 101 10 [1,3,0,7,9,0,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130971
  decide +kernel

theorem step205840 : Forces 13 101 12 [1,3,0,7,0,9,0,6,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step205841 : Forces 13 101 12 [1,3,11,7,0,9,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296717 : Forces 13 101 13 [1,3,0,7,11,9,0,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296718 : Forces 13 101 13 [1,3,12,7,11,9,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296719 : Forces 13 101 13 [1,3,0,7,11,9,12,6,0,5,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step296720 : Forces 13 101 13 [1,3,0,7,11,9,0,6,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step205842 : Forces 13 101 12 [1,3,0,7,11,9,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step296717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296719⟩, True.intro⟩, step296720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296721 : Forces 13 101 13 [1,3,0,7,0,9,11,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step296722 : Forces 13 101 13 [1,3,12,7,0,9,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416498 : Forces 13 101 15 [1,3,0,7,12,9,11,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416499 : Forces 13 101 15 [1,3,14,7,12,9,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step416500 : Forces 13 101 15 [1,3,0,7,12,9,11,6,14,5,8,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step373995 : Forces 13 101 14 [1,3,0,7,12,9,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step416498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296723 : Forces 13 101 13 [1,3,0,7,12,9,11,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step373995
  decide +kernel

theorem step296724 : Forces 13 101 13 [1,3,0,7,0,9,11,6,12,5,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step205843 : Forces 13 101 12 [1,3,0,7,0,9,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step296721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296722⟩, True.intro⟩, step296723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205844 : Forces 13 101 12 [1,3,0,7,0,9,0,6,11,5,8,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step130972 : Forces 13 101 11 [1,3,0,7,0,9,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step205840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205841⟩, True.intro⟩, step205842⟩, True.intro⟩, step205843⟩, True.intro⟩, step205844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72263 : Forces 13 101 10 [1,3,0,7,0,9,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step130972
  decide +kernel

theorem step72264 : Forces 13 101 10 [1,3,0,7,0,0,9,6,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step72265 : Forces 13 101 10 [1,3,0,7,0,0,0,6,9,5,8,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step33570 : Forces 13 101 9 [1,3,0,7,0,0,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step72260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72261⟩, True.intro⟩, step72262⟩, step72263⟩, step72264⟩, True.intro⟩, step72265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14741 : Forces 13 101 8 [1,3,0,7,0,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step33564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33565⟩, True.intro⟩, step33566⟩, step33567⟩, step33568⟩, True.intro⟩, step33569⟩, True.intro⟩, step33570⟩, True.intro⟩
  decide +kernel

theorem step33571 : Forces 13 101 9 [1,3,0,0,7,0,0,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step72266 : Forces 13 101 10 [1,3,8,0,7,0,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step72267 : Forces 13 101 10 [1,3,8,9,7,0,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step130973 : Forces 13 101 11 [1,3,8,0,7,9,0,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step130974 : Forces 13 101 11 [1,3,8,10,7,9,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step130975 : Forces 13 101 11 [1,3,8,0,7,9,10,6,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step130976 : Forces 13 101 11 [1,3,8,0,7,9,0,6,10,5,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step130977 : Forces 13 101 11 [1,3,8,0,7,9,0,6,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72268 : Forces 13 101 10 [1,3,8,0,7,9,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step130973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130974⟩, True.intro⟩, True.intro⟩, step130975⟩, True.intro⟩, step130976⟩, True.intro⟩, step130977⟩, True.intro⟩
  decide +kernel

theorem step130978 : Forces 13 101 11 [1,3,8,0,7,0,9,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step130979 : Forces 13 101 11 [1,3,8,10,7,0,9,6,0,5,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step373996 : Forces 13 101 14 [1,3,8,0,7,10,9,6,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step373997 : Forces 13 101 14 [1,3,8,13,7,10,9,6,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step373998 : Forces 13 101 14 [1,3,8,0,7,10,9,6,13,5,0,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step373999 : Forces 13 101 14 [1,3,8,0,7,10,9,6,0,5,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step296725 : Forces 13 101 13 [1,3,8,0,7,10,9,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step373996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373998⟩, True.intro⟩, step373999⟩, True.intro⟩
  decide +kernel

theorem step205845 : Forces 13 101 12 [1,3,8,0,7,10,9,6,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step296725
  decide +kernel

theorem step130980 : Forces 13 101 11 [1,3,8,0,7,10,9,6,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step205845
  decide +kernel

theorem step130981 : Forces 13 101 11 [1,3,8,0,7,0,9,6,10,5,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step130982 : Forces 13 101 11 [1,3,8,0,7,0,9,6,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72269 : Forces 13 101 10 [1,3,8,0,7,0,9,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step130978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130979⟩, True.intro⟩, step130980⟩, True.intro⟩, True.intro⟩, step130981⟩, True.intro⟩, step130982⟩, True.intro⟩
  decide +kernel

theorem step72270 : Forces 13 101 10 [1,3,8,0,7,0,0,6,9,5,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d4316918b4154c831468a41852082902),(526,p 0xc96b50f3463142108),(526,p 0x318c)] ?_
  decide +kernel

theorem step72271 : Forces 13 101 10 [1,3,8,0,7,0,0,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33572 : Forces 13 101 9 [1,3,8,0,7,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72267⟩, True.intro⟩, step72268⟩, step72269⟩, True.intro⟩, step72270⟩, True.intro⟩, step72271⟩, True.intro⟩
  decide +kernel

theorem step72272 : Forces 13 101 10 [1,3,0,8,7,0,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step72273 : Forces 13 101 10 [1,3,9,8,7,0,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step130983 : Forces 13 101 11 [1,3,0,8,7,9,0,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130984 : Forces 13 101 11 [1,3,10,8,7,9,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step130985 : Forces 13 101 11 [1,3,0,8,7,9,10,6,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step130986 : Forces 13 101 11 [1,3,0,8,7,9,0,6,10,5,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step130987 : Forces 13 101 11 [1,3,0,8,7,9,0,6,0,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step72274 : Forces 13 101 10 [1,3,0,8,7,9,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step130983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130985⟩, True.intro⟩, step130986⟩, True.intro⟩, step130987⟩, True.intro⟩
  decide +kernel

theorem step72275 : Forces 13 101 10 [1,3,0,8,7,0,9,6,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step72276 : Forces 13 101 10 [1,3,0,8,7,0,0,6,9,5,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step130988 : Forces 13 101 11 [1,3,0,8,7,0,0,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step130989 : Forces 13 101 11 [1,3,10,8,7,0,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296726 : Forces 13 101 13 [1,3,0,8,7,10,0,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296727 : Forces 13 101 13 [1,3,12,8,7,10,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374000 : Forces 13 101 14 [1,3,0,8,7,10,12,6,0,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374001 : Forces 13 101 14 [1,3,13,8,7,10,12,6,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374002 : Forces 13 101 14 [1,3,0,8,7,10,12,6,13,5,9,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step296728 : Forces 13 101 13 [1,3,0,8,7,10,12,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step374000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296729 : Forces 13 101 13 [1,3,0,8,7,10,0,6,12,5,9,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step205846 : Forces 13 101 12 [1,3,0,8,7,10,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step296726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296728⟩, True.intro⟩, step296729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130990 : Forces 13 101 11 [1,3,0,8,7,10,0,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205846
  decide +kernel

theorem step130991 : Forces 13 101 11 [1,3,0,8,7,0,10,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step130992 : Forces 13 101 11 [1,3,0,8,7,0,0,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step72277 : Forces 13 101 10 [1,3,0,8,7,0,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step130988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130989⟩, True.intro⟩, True.intro⟩, step130990⟩, step130991⟩, True.intro⟩, step130992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33573 : Forces 13 101 9 [1,3,0,8,7,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72273⟩, True.intro⟩, True.intro⟩, step72274⟩, step72275⟩, True.intro⟩, step72276⟩, True.intro⟩, step72277⟩, True.intro⟩
  decide +kernel

theorem step72278 : Forces 13 101 10 [1,3,0,0,7,8,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step130993 : Forces 13 101 11 [1,3,9,0,7,8,0,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step130994 : Forces 13 101 11 [1,3,9,10,7,8,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step205847 : Forces 13 101 12 [1,3,9,0,7,8,10,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step205848 : Forces 13 101 12 [1,3,9,11,7,8,10,6,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step205849 : Forces 13 101 12 [1,3,9,0,7,8,10,6,11,5,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step205850 : Forces 13 101 12 [1,3,9,0,7,8,10,6,0,5,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step130995 : Forces 13 101 11 [1,3,9,0,7,8,10,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step205847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205849⟩, True.intro⟩, step205850⟩, True.intro⟩
  decide +kernel

theorem step130996 : Forces 13 101 11 [1,3,9,0,7,8,0,6,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step130997 : Forces 13 101 11 [1,3,9,0,7,8,0,6,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step72279 : Forces 13 101 10 [1,3,9,0,7,8,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step130993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130994⟩, True.intro⟩, True.intro⟩, step130995⟩, True.intro⟩, step130996⟩, True.intro⟩, step130997⟩, True.intro⟩
  decide +kernel

theorem step130998 : Forces 13 101 11 [1,3,0,9,7,8,0,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130999 : Forces 13 101 11 [1,3,10,9,7,8,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step131000 : Forces 13 101 11 [1,3,0,9,7,8,10,6,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step131001 : Forces 13 101 11 [1,3,0,9,7,8,0,6,10,5,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step131002 : Forces 13 101 11 [1,3,0,9,7,8,0,6,0,5,10,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step72280 : Forces 13 101 10 [1,3,0,9,7,8,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step130998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131000⟩, True.intro⟩, step131001⟩, True.intro⟩, step131002⟩, True.intro⟩
  decide +kernel

theorem step72281 : Forces 13 101 10 [1,3,0,0,7,8,9,6,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step72282 : Forces 13 101 10 [1,3,0,0,7,8,0,6,9,5,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step131003 : Forces 13 101 11 [1,3,0,0,7,8,0,6,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step131004 : Forces 13 101 11 [1,3,10,0,7,8,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296730 : Forces 13 101 13 [1,3,0,10,7,8,0,6,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296731 : Forces 13 101 13 [1,3,12,10,7,8,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step374003 : Forces 13 101 14 [1,3,0,10,7,8,12,6,0,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374004 : Forces 13 101 14 [1,3,13,10,7,8,12,6,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step374005 : Forces 13 101 14 [1,3,0,10,7,8,12,6,13,5,9,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step296732 : Forces 13 101 13 [1,3,0,10,7,8,12,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step374003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296733 : Forces 13 101 13 [1,3,0,10,7,8,0,6,12,5,9,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step205851 : Forces 13 101 12 [1,3,0,10,7,8,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step296730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296732⟩, True.intro⟩, step296733⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131005 : Forces 13 101 11 [1,3,0,10,7,8,0,6,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205851
  decide +kernel

theorem step131006 : Forces 13 101 11 [1,3,0,0,7,8,10,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step131007 : Forces 13 101 11 [1,3,0,0,7,8,0,6,10,5,9,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step72283 : Forces 13 101 10 [1,3,0,0,7,8,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step131003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131004⟩, step131005⟩, True.intro⟩, True.intro⟩, step131006⟩, True.intro⟩, step131007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33574 : Forces 13 101 9 [1,3,0,0,7,8,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72279⟩, step72280⟩, True.intro⟩, True.intro⟩, step72281⟩, True.intro⟩, step72282⟩, True.intro⟩, step72283⟩, True.intro⟩
  decide +kernel

theorem step72284 : Forces 13 101 10 [1,3,0,0,7,0,8,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step131008 : Forces 13 101 11 [1,3,9,0,7,0,8,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step131009 : Forces 13 101 11 [1,3,9,10,7,0,8,6,0,5,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step205852 : Forces 13 101 12 [1,3,9,0,7,10,8,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step205853 : Forces 13 101 12 [1,3,9,11,7,10,8,6,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step205854 : Forces 13 101 12 [1,3,9,0,7,10,8,6,11,5,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step205855 : Forces 13 101 12 [1,3,9,0,7,10,8,6,0,5,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step131010 : Forces 13 101 11 [1,3,9,0,7,10,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step205852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205854⟩, True.intro⟩, step205855⟩, True.intro⟩
  decide +kernel

theorem step131011 : Forces 13 101 11 [1,3,9,0,7,0,8,6,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step131012 : Forces 13 101 11 [1,3,9,0,7,0,8,6,0,5,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step72285 : Forces 13 101 10 [1,3,9,0,7,0,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131009⟩, True.intro⟩, step131010⟩, True.intro⟩, True.intro⟩, step131011⟩, True.intro⟩, step131012⟩, True.intro⟩
  decide +kernel

theorem step131013 : Forces 13 101 11 [1,3,0,9,7,0,8,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step131014 : Forces 13 101 11 [1,3,10,9,7,0,8,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step205856 : Forces 13 101 12 [1,3,0,9,7,10,8,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205857 : Forces 13 101 12 [1,3,11,9,7,10,8,6,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step205858 : Forces 13 101 12 [1,3,0,9,7,10,8,6,11,5,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step205859 : Forces 13 101 12 [1,3,0,9,7,10,8,6,0,5,11,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step131015 : Forces 13 101 11 [1,3,0,9,7,10,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step205856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205858⟩, True.intro⟩, step205859⟩, True.intro⟩
  decide +kernel

theorem step131016 : Forces 13 101 11 [1,3,0,9,7,0,8,6,10,5,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step205860 : Forces 13 101 12 [1,3,0,9,7,0,8,6,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step205861 : Forces 13 101 12 [1,3,11,9,7,0,8,6,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step374006 : Forces 13 101 14 [1,3,0,9,7,11,8,6,0,5,10,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step374007 : Forces 13 101 14 [1,3,13,9,7,11,8,6,0,5,10,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step374008 : Forces 13 101 14 [1,3,0,9,7,11,8,6,13,5,10,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step296734 : Forces 13 101 13 [1,3,0,9,7,11,8,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step374006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step374007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step374008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205862 : Forces 13 101 12 [1,3,0,9,7,11,8,6,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step296734
  decide +kernel

theorem step205863 : Forces 13 101 12 [1,3,0,9,7,0,8,6,11,5,10,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step131017 : Forces 13 101 11 [1,3,0,9,7,0,8,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step205860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205861⟩, True.intro⟩, True.intro⟩, step205862⟩, True.intro⟩, True.intro⟩, step205863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72286 : Forces 13 101 10 [1,3,0,9,7,0,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131014⟩, True.intro⟩, True.intro⟩, step131015⟩, True.intro⟩, True.intro⟩, step131016⟩, True.intro⟩, step131017⟩, True.intro⟩
  decide +kernel

theorem step131018 : Forces 13 101 11 [1,3,0,0,7,9,8,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step131019 : Forces 13 101 11 [1,3,10,0,7,9,8,6,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step131020 : Forces 13 101 11 [1,3,0,10,7,9,8,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step131021 : Forces 13 101 11 [1,3,0,0,7,9,8,6,10,5,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step131022 : Forces 13 101 11 [1,3,0,0,7,9,8,6,0,5,10,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step72287 : Forces 13 101 10 [1,3,0,0,7,9,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step131018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131019⟩, step131020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131021⟩, True.intro⟩, step131022⟩, True.intro⟩
  decide +kernel

theorem step72288 : Forces 13 101 10 [1,3,0,0,7,0,8,6,9,5,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step72289 : Forces 13 101 10 [1,3,0,0,7,0,8,6,0,5,9,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step33575 : Forces 13 101 9 [1,3,0,0,7,0,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step72284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72285⟩, step72286⟩, True.intro⟩, step72287⟩, True.intro⟩, True.intro⟩, step72288⟩, True.intro⟩, step72289⟩, True.intro⟩
  decide +kernel

theorem step33576 : Forces 13 101 9 [1,3,0,0,7,0,0,6,8,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step72290 : Forces 13 101 10 [1,3,0,0,7,0,0,6,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step72291 : Forces 13 101 10 [1,3,9,0,7,0,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step205864 : Forces 13 101 12 [1,3,0,9,7,0,0,6,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step205865 : Forces 13 101 12 [1,3,11,9,7,0,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296735 : Forces 13 101 13 [1,3,0,9,7,11,0,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296736 : Forces 13 101 13 [1,3,12,9,7,11,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296737 : Forces 13 101 13 [1,3,0,9,7,11,12,6,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step296738 : Forces 13 101 13 [1,3,0,9,7,11,0,6,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step205866 : Forces 13 101 12 [1,3,0,9,7,11,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step296735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296736⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296737⟩, True.intro⟩, step296738⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296739 : Forces 13 101 13 [1,3,0,9,7,0,11,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296740 : Forces 13 101 13 [1,3,12,9,7,0,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416501 : Forces 13 101 15 [1,3,0,9,7,12,11,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416502 : Forces 13 101 15 [1,3,14,9,7,12,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step416503 : Forces 13 101 15 [1,3,0,9,7,12,11,6,14,5,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step374009 : Forces 13 101 14 [1,3,0,9,7,12,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step416501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296741 : Forces 13 101 13 [1,3,0,9,7,12,11,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step374009
  decide +kernel

theorem step296742 : Forces 13 101 13 [1,3,0,9,7,0,11,6,12,5,8,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step205867 : Forces 13 101 12 [1,3,0,9,7,0,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step296739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296740⟩, True.intro⟩, True.intro⟩, step296741⟩, True.intro⟩, True.intro⟩, step296742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205868 : Forces 13 101 12 [1,3,0,9,7,0,0,6,11,5,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step131023 : Forces 13 101 11 [1,3,0,9,7,0,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step205864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205865⟩, True.intro⟩, True.intro⟩, step205866⟩, step205867⟩, True.intro⟩, step205868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72292 : Forces 13 101 10 [1,3,0,9,7,0,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step131023
  decide +kernel

theorem step205869 : Forces 13 101 12 [1,3,0,0,7,9,0,6,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step205870 : Forces 13 101 12 [1,3,11,0,7,9,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step296743 : Forces 13 101 13 [1,3,0,11,7,9,0,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step296744 : Forces 13 101 13 [1,3,12,11,7,9,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step296745 : Forces 13 101 13 [1,3,0,11,7,9,12,6,0,5,8,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step296746 : Forces 13 101 13 [1,3,0,11,7,9,0,6,12,5,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step205871 : Forces 13 101 12 [1,3,0,11,7,9,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step296743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296745⟩, True.intro⟩, step296746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296747 : Forces 13 101 13 [1,3,0,0,7,9,11,6,0,5,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step296748 : Forces 13 101 13 [1,3,12,0,7,9,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step416504 : Forces 13 101 15 [1,3,0,12,7,9,11,6,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step416505 : Forces 13 101 15 [1,3,14,12,7,9,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step416506 : Forces 13 101 15 [1,3,0,12,7,9,11,6,14,5,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step374010 : Forces 13 101 14 [1,3,0,12,7,9,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step416504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296749 : Forces 13 101 13 [1,3,0,12,7,9,11,6,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step374010
  decide +kernel

theorem step296750 : Forces 13 101 13 [1,3,0,0,7,9,11,6,12,5,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step205872 : Forces 13 101 12 [1,3,0,0,7,9,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step296747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296748⟩, step296749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step296750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205873 : Forces 13 101 12 [1,3,0,0,7,9,0,6,11,5,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step131024 : Forces 13 101 11 [1,3,0,0,7,9,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step205869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205870⟩, step205871⟩, True.intro⟩, True.intro⟩, step205872⟩, True.intro⟩, step205873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72293 : Forces 13 101 10 [1,3,0,0,7,9,0,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step131024
  decide +kernel

theorem step72294 : Forces 13 101 10 [1,3,0,0,7,0,9,6,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step72295 : Forces 13 101 10 [1,3,0,0,7,0,0,6,9,5,8,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step33577 : Forces 13 101 9 [1,3,0,0,7,0,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step72290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72291⟩, step72292⟩, True.intro⟩, step72293⟩, step72294⟩, True.intro⟩, step72295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14742 : Forces 13 101 8 [1,3,0,0,7,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step33571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33572⟩, step33573⟩, True.intro⟩, step33574⟩, step33575⟩, True.intro⟩, step33576⟩, True.intro⟩, step33577⟩, True.intro⟩
  decide +kernel

end Pure13L101
