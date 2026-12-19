import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6287 : Forces 13 101 7 [1,0,0,4,0,0,0,5,0,2,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d34472905962882),(1,p 0x19316a324a504d13c62904922082),(1,p 0x19316a264a5044f34529038e1882)] ?_
  decide +kernel

theorem step29211 : Forces 13 101 9 [1,6,0,4,0,0,0,5,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step29212 : Forces 13 101 9 [1,6,8,4,0,0,0,5,0,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step29213 : Forces 13 101 9 [1,6,0,4,8,0,0,5,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step62159 : Forces 13 101 10 [1,6,0,4,0,8,0,5,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step62160 : Forces 13 101 10 [1,6,9,4,0,8,0,5,0,2,0,3] [] Required := by
  refine priced 10000 [(588,p 0x19316a32625054839888e520528c2944),(588,p 0x64c5a8b94941120e61e3148),(589,p 0x19316a1494911ce61a2948)] ?_
  decide +kernel

theorem step62161 : Forces 13 101 10 [1,6,0,4,9,8,0,5,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62162 : Forces 13 101 10 [1,6,0,4,0,8,9,5,0,2,0,3] [] Required := by
  refine priced 5000 [(263,p 0x3262d464c4a05a4e292622414834518828c2),(329,p 0xc98b51529281e314824418820c2),(66,p 0xc98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step62163 : Forces 13 101 10 [1,6,0,4,0,8,0,5,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114976 : Forces 13 101 11 [1,6,0,4,0,8,0,5,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114977 : Forces 13 101 11 [1,6,10,4,0,8,0,5,0,2,9,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step114978 : Forces 13 101 11 [1,6,0,4,10,8,0,5,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step359140 : Forces 13 101 14 [1,6,0,4,0,8,10,5,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359141 : Forces 13 101 14 [1,6,13,4,0,8,10,5,0,2,9,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step359142 : Forces 13 101 14 [1,6,0,4,13,8,10,5,0,2,9,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e34518828c2)] ?_
  decide +kernel

theorem step359143 : Forces 13 101 14 [1,6,0,4,0,8,10,5,13,2,9,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step270602 : Forces 13 101 13 [1,6,0,4,0,8,10,5,0,2,9,3] [] Required := by
  refine splitGap ?_ step359140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359141⟩, True.intro⟩, step359142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182850 : Forces 13 101 12 [1,6,0,4,0,8,10,5,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270602
  decide +kernel

theorem step114979 : Forces 13 101 11 [1,6,0,4,0,8,10,5,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182850
  decide +kernel

theorem step114980 : Forces 13 101 11 [1,6,0,4,0,8,0,5,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62164 : Forces 13 101 10 [1,6,0,4,0,8,0,5,0,2,9,3] [] Required := by
  refine splitGap ?_ step114976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114977⟩, True.intro⟩, step114978⟩, True.intro⟩, step114979⟩, True.intro⟩, step114980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29214 : Forces 13 101 9 [1,6,0,4,0,8,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step62159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62160⟩, True.intro⟩, step62161⟩, True.intro⟩, step62162⟩, True.intro⟩, step62163⟩, True.intro⟩, step62164⟩, True.intro⟩
  decide +kernel

theorem step62165 : Forces 13 101 10 [1,6,0,4,0,0,8,5,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step62166 : Forces 13 101 10 [1,6,9,4,0,0,8,5,0,2,0,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step62167 : Forces 13 101 10 [1,6,0,4,9,0,8,5,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step62168 : Forces 13 101 10 [1,6,0,4,0,9,8,5,0,2,0,3] [] Required := by
  refine priced 5000 [(263,p 0x3262d464c4a05a4e292622414834518828c2),(329,p 0xc98b51529281e314824418820c2),(66,p 0xc98b51529281a294824418820c2)] ?_
  decide +kernel

theorem step62169 : Forces 13 101 10 [1,6,0,4,0,0,8,5,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step114981 : Forces 13 101 11 [1,6,0,4,0,0,8,5,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step114982 : Forces 13 101 11 [1,6,10,4,0,0,8,5,0,2,9,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step114983 : Forces 13 101 11 [1,6,0,4,10,0,8,5,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step434370 : Forces 13 101 16 [1,6,0,4,0,10,8,5,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step434371 : Forces 13 101 16 [1,6,15,4,0,10,8,5,0,2,9,3] [] Required := by
  refine priced 4 [(1,p 0x1529281a2948)] ?_
  decide +kernel

theorem step445302 : Forces 13 101 17 [1,6,0,4,15,10,8,5,0,2,9,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445303 : Forces 13 101 17 [1,6,16,4,15,10,8,5,0,2,9,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step445304 : Forces 13 101 17 [1,6,0,4,15,10,8,5,16,2,9,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step434372 : Forces 13 101 16 [1,6,0,4,15,10,8,5,0,2,9,3] [] Required := by
  refine splitGap ?_ step445302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434373 : Forces 13 101 16 [1,6,0,4,0,10,8,5,15,2,9,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step409157 : Forces 13 101 15 [1,6,0,4,0,10,8,5,0,2,9,3] [] Required := by
  refine splitGap ?_ step434370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434371⟩, True.intro⟩, step434372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359144 : Forces 13 101 14 [1,6,0,4,0,10,8,5,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409157
  decide +kernel

theorem step270603 : Forces 13 101 13 [1,6,0,4,0,10,8,5,0,2,9,3] [] Required := by
  refine advance 6 8 ?_ step359144
  decide +kernel

theorem step182851 : Forces 13 101 12 [1,6,0,4,0,10,8,5,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270603
  decide +kernel

theorem step114984 : Forces 13 101 11 [1,6,0,4,0,10,8,5,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182851
  decide +kernel

theorem step114985 : Forces 13 101 11 [1,6,0,4,0,0,8,5,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62170 : Forces 13 101 10 [1,6,0,4,0,0,8,5,0,2,9,3] [] Required := by
  refine splitGap ?_ step114981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114982⟩, True.intro⟩, step114983⟩, step114984⟩, True.intro⟩, True.intro⟩, step114985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29215 : Forces 13 101 9 [1,6,0,4,0,0,8,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step62165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62166⟩, True.intro⟩, step62167⟩, step62168⟩, True.intro⟩, True.intro⟩, step62169⟩, True.intro⟩, step62170⟩, True.intro⟩
  decide +kernel

theorem step29216 : Forces 13 101 9 [1,6,0,4,0,0,0,5,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step62171 : Forces 13 101 10 [1,6,0,4,0,0,0,5,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step62172 : Forces 13 101 10 [1,6,9,4,0,0,0,5,0,2,8,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step62173 : Forces 13 101 10 [1,6,0,4,9,0,0,5,0,2,8,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step270604 : Forces 13 101 13 [1,6,0,4,0,9,0,5,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step270605 : Forces 13 101 13 [1,6,12,4,0,9,0,5,0,2,8,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step270606 : Forces 13 101 13 [1,6,0,4,12,9,0,5,0,2,8,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step409158 : Forces 13 101 15 [1,6,0,4,0,9,12,5,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409159 : Forces 13 101 15 [1,6,14,4,0,9,12,5,0,2,8,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step434374 : Forces 13 101 16 [1,6,0,4,14,9,12,5,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434375 : Forces 13 101 16 [1,6,15,4,14,9,12,5,0,2,8,3] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step434376 : Forces 13 101 16 [1,6,0,4,14,9,12,5,15,2,8,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step409160 : Forces 13 101 15 [1,6,0,4,14,9,12,5,0,2,8,3] [] Required := by
  refine splitGap ?_ step434374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409161 : Forces 13 101 15 [1,6,0,4,0,9,12,5,14,2,8,3] [] Required := by
  refine collision 5 7 7 10 21 ?_
  decide +kernel

theorem step359145 : Forces 13 101 14 [1,6,0,4,0,9,12,5,0,2,8,3] [] Required := by
  refine splitGap ?_ step409158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409159⟩, True.intro⟩, step409160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270607 : Forces 13 101 13 [1,6,0,4,0,9,12,5,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359145
  decide +kernel

theorem step270608 : Forces 13 101 13 [1,6,0,4,0,9,0,5,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182852 : Forces 13 101 12 [1,6,0,4,0,9,0,5,0,2,8,3] [] Required := by
  refine splitGap ?_ step270604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270605⟩, True.intro⟩, step270606⟩, True.intro⟩, step270607⟩, True.intro⟩, step270608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114986 : Forces 13 101 11 [1,6,0,4,0,9,0,5,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182852
  decide +kernel

theorem step62174 : Forces 13 101 10 [1,6,0,4,0,9,0,5,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114986
  decide +kernel

theorem step62175 : Forces 13 101 10 [1,6,0,4,0,0,9,5,0,2,8,3] [] Required := by
  refine priced 4999 [(147,p 0xc98940c49caa2414834518828c2),(294,p 0xc98940a49c89e31482c418820c2),(1471,p 0x34529418c6)] ?_
  decide +kernel

theorem step62176 : Forces 13 101 10 [1,6,0,4,0,0,0,5,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29217 : Forces 13 101 9 [1,6,0,4,0,0,0,5,0,2,8,3] [] Required := by
  refine splitGap ?_ step62171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62172⟩, True.intro⟩, step62173⟩, step62174⟩, step62175⟩, True.intro⟩, step62176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13394 : Forces 13 101 8 [1,6,0,4,0,0,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step29211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29212⟩, True.intro⟩, step29213⟩, step29214⟩, step29215⟩, True.intro⟩, step29216⟩, True.intro⟩, step29217⟩, True.intro⟩
  decide +kernel

theorem step6288 : Forces 13 101 7 [1,6,0,4,0,0,0,5,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step13394
  decide +kernel

theorem step6289 : Forces 13 101 7 [1,0,6,4,0,0,0,5,0,2,0,3] [] Required := by
  refine priced 10002 [(388,p 0xc98b519312832aa2414820a31a3082),(292,p 0xc98b5192d282289a314818a3162882),(48,p 0xc98b51529282289a314818a3122082),(583,p 0x64c5a8a94941144b14a4122082)] ?_
  decide +kernel

theorem step6290 : Forces 13 101 7 [1,0,0,4,6,0,0,5,0,2,0,3] [] Required := by
  refine priced 42 [(1,p 0xc98b51931282e990628831079a3082),(1,p 0xc98b51931282e89062883106962882),(1,p 0xc98b51931282a89062883106962882),(1,p 0xc98b51931282689062873105962882)] ?_
  decide +kernel

theorem step13395 : Forces 13 101 8 [1,0,0,4,0,6,0,5,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step13396 : Forces 13 101 8 [1,7,0,4,0,6,0,5,0,2,0,3] [] Required := by
  refine priced 9997 [(294,p 0x64c5a8c98941728e622414834618830c2),(294,p 0x64c5a8c98941728e622414834518828c2),(588,p 0x64c5a8a94941120e61a314824418820c2),(2353,p 0x5ad6)] ?_
  decide +kernel

theorem step13397 : Forces 13 101 8 [1,0,7,4,0,6,0,5,0,2,0,3] [] Required := by
  refine priced 10002 [(515,p 0x64c5a8c98941728e622414818a31a3082),(73,p 0x64c5a8c96941120e61a314814a3122082),(588,p 0x3262d454a4a0890730d14a4122082),(221,p 0x3262d44c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step13398 : Forces 13 101 8 [1,0,0,4,7,6,0,5,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c98941520e61072883906962882)] ?_
  decide +kernel

theorem step13399 : Forces 13 101 8 [1,0,0,4,0,6,7,5,0,2,0,3] [] Required := by
  refine priced 10002 [(323,p 0x64c5a8c98940c49c524c44829079a3082),(322,p 0x64c5a8c98940b49c524c4482906962882),(323,p 0x19316a2a52503462904922082),(645,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step13400 : Forces 13 101 8 [1,0,0,4,0,6,0,5,7,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc4472905962882),(1,p 0x3262d431692641cc3c62904922082),(1,p 0x19316a2239cc34529038e1882)] ?_
  decide +kernel

theorem step13401 : Forces 13 101 8 [1,0,0,4,0,6,0,5,0,2,7,3] [] Required := by
  refine priced 16 [(1,p 0x1931282a49cc4482906962882),(1,p 0x1729282241cc3462904922082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step6291 : Forces 13 101 7 [1,0,0,4,0,6,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step13395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13396⟩, step13397⟩, True.intro⟩, step13398⟩, True.intro⟩, step13399⟩, True.intro⟩, step13400⟩, True.intro⟩, step13401⟩, True.intro⟩
  decide +kernel

theorem step6292 : Forces 13 101 7 [1,0,0,4,0,0,6,5,0,2,0,3] [] Required := by
  refine priced 10000 [(31,p 0xc98b519312818939544829089e3882),(251,p 0xc98b51931281893954482906962882),(422,p 0xc98b51931281693914482905962882),(470,p 0x64c5a8a9294113452904922082),(375,p 0x3262d43c529438a1082)] ?_
  decide +kernel

theorem step6293 : Forces 13 101 7 [1,0,0,4,0,0,0,5,6,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d34472905962882),(1,p 0x64c5a862d24d13c62904922082),(1,p 0x3262d444f34529038e1882)] ?_
  decide +kernel

theorem step6294 : Forces 13 101 7 [1,0,0,4,0,0,0,5,0,2,6,3] [] Required := by
  refine priced 10005 [(245,p 0x3262506554482906962882),(353,p 0x3262505514482906962882),(435,p 0x325a504513462905922082),(326,p 0x3cd2c529038a1082),(652,p 0x3c631838a1082),(326,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step2446 : Forces 13 101 6 [1,0,0,4,0,0,0,5,0,2,0,3] [] Required := by
  refine splitGap ?_ step6287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6288⟩, step6289⟩, True.intro⟩, step6290⟩, step6291⟩, step6292⟩, True.intro⟩, step6293⟩, True.intro⟩, step6294⟩, True.intro⟩
  decide +kernel

theorem step2447 : Forces 13 101 6 [1,0,0,4,0,0,0,0,5,2,0,3] [] Required := by
  refine priced 10004 [(60,p 0x19316a18b4996595ca29079a3082),(75,p 0x19316a18b4996573c72905962882),(507,p 0x19316a18b4995513c72905962882),(75,p 0x19316a18b4995513c72904922082),(6,p 0x19316a18b4934d13c62904922082),(583,p 0x19316a18b4934cf3c62904922082),(34,p 0x64c5a862d244f3cf18a40a1082)] ?_
  decide +kernel

theorem step2448 : Forces 13 101 6 [1,0,0,4,0,0,0,0,0,2,5,3] [] Required := by
  refine priced 16 [(1,p 0x6595513c72905922082),(1,p 0x6554513c72905922082),(2,p 0x44f34529438a1082)] ?_
  decide +kernel

theorem step2449 : Forces 13 101 6 [1,0,0,0,4,0,0,0,0,2,0,3] [5] Required := by
  refine priced 18 [(1,p 0x3262d46594d320c51e5962882),(1,p 0x3262d46534d11cc51a4922082),(1,p 0x3262d44d344f18c51638e1882)] ?_
  decide +kernel

theorem step13402 : Forces 13 101 8 [1,5,0,0,4,0,0,0,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca6990628f2c518828c2),(1,p 0x19316a329a688e628d24418820c2),(1,p 0x19316a269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step13403 : Forces 13 101 8 [1,5,7,0,4,0,0,0,0,2,0,3] [] Required := by
  refine priced 11 [(1,p 0xc98b5195d544831468c41852082902),(1,p 0xc98b5154513c63142108)] ?_
  decide +kernel

theorem step13404 : Forces 13 101 8 [1,5,0,7,4,0,0,0,0,2,0,3] [] Required := by
  refine priced 10000 [(316,p 0xc98b519655448314418834518828c2),(633,p 0xc98b5195d544831439882c518828c2),(127,p 0xc98b5195513c731439882c518828c2),(190,p 0xc98b51544f3c63143188),(126,p 0x19316a2279a318a)] ?_
  decide +kernel

theorem step29218 : Forces 13 101 9 [1,5,0,0,4,7,0,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step29219 : Forces 13 101 9 [1,5,8,0,4,7,0,0,0,2,0,3] [] Required := by
  refine priced 9998 [(571,p 0x64c5a8cb2a94730839478c41862083102),(143,p 0x64c5a8caa890730739468c41852082902),(715,p 0x3262d45514473982108),(428,p 0x3262d45513c73982108)] ?_
  decide +kernel

theorem step29220 : Forces 13 101 9 [1,5,0,8,4,7,0,0,0,2,0,3] [] Required := by
  refine priced 10003 [(283,p 0x64c5a8cb2a94730839441c834618830c2),(472,p 0x64c5a8cb2a90730839441c834618830c2),(943,p 0x3262d45513c739818c6),(189,p 0xb5ac4210)] ?_
  decide +kernel

theorem step29221 : Forces 13 101 9 [1,5,0,0,4,7,8,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e210610828f2c418820c2),(1,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step62177 : Forces 13 101 10 [1,5,0,0,4,7,0,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step114987 : Forces 13 101 11 [1,5,9,0,4,7,0,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step114988 : Forces 13 101 11 [1,5,9,10,4,7,0,8,0,2,0,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step114989 : Forces 13 101 11 [1,5,9,0,4,7,10,8,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d454a4a068a41842082102),(3,p 0xc98b5152928162106)] ?_
  decide +kernel

theorem step114990 : Forces 13 101 11 [1,5,9,0,4,7,0,8,10,2,0,3] [] Required := by
  refine priced 10002 [(75,p 0x19316a18b48c5a0a92730839478c41852082902),(298,p 0x19316a18b48c5a0a92730839478a41852082902),(75,p 0x19316a18b48c5a0992730839478a41852082902),(74,p 0x19316a18b48c5a0990730839478a41852082902),(299,p 0x19316a18b48c5a0990730839468a41852082902),(75,p 0x64c5a862d244839841ca34520c2904),(149,p 0x64c5a888e73073943108),(373,p 0x64c5a888e73073942908),(149,p 0x3262d43c73982908),(75,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step114991 : Forces 13 101 11 [1,5,9,0,4,7,0,8,0,2,10,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step62178 : Forces 13 101 10 [1,5,9,0,4,7,0,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step114987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114988⟩, True.intro⟩, True.intro⟩, step114989⟩, True.intro⟩, step114990⟩, True.intro⟩, step114991⟩, True.intro⟩
  decide +kernel

theorem step62179 : Forces 13 101 10 [1,5,0,9,4,7,0,8,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62180 : Forces 13 101 10 [1,5,0,0,4,7,9,8,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62181 : Forces 13 101 10 [1,5,0,0,4,7,0,8,9,2,0,3] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step62182 : Forces 13 101 10 [1,5,0,0,4,7,0,8,0,2,9,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step29222 : Forces 13 101 9 [1,5,0,0,4,7,0,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step62177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62178⟩, step62179⟩, True.intro⟩, True.intro⟩, step62180⟩, True.intro⟩, step62181⟩, True.intro⟩, step62182⟩, True.intro⟩
  decide +kernel

theorem step29223 : Forces 13 101 9 [1,5,0,0,4,7,0,0,8,2,0,3] [] Required := by
  refine priced 9999 [(103,p 0x64c5a862d265928e614728f34618830c2),(464,p 0x64c5a862d265528e612728f34618830c2),(309,p 0x64c5a862d254f1ce60e728d24318818c2),(258,p 0x64c5a862d254f1ce60e728b24318818c2),(309,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step29224 : Forces 13 101 9 [1,5,0,0,4,7,0,0,0,2,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step13405 : Forces 13 101 8 [1,5,0,0,4,7,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29219⟩, step29220⟩, True.intro⟩, True.intro⟩, step29221⟩, step29222⟩, step29223⟩, True.intro⟩, step29224⟩, True.intro⟩
  decide +kernel

theorem step29225 : Forces 13 101 9 [1,5,0,0,4,0,7,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step29226 : Forces 13 101 9 [1,5,8,0,4,0,7,0,0,2,0,3] [] Required := by
  refine priced 10001 [(811,p 0x64c5a8cae520e44831468a41852082902),(540,p 0x19316a2a990838f1cc5162106),(541,p 0x64c5a8aa2420e3c73142908)] ?_
  decide +kernel

theorem step29227 : Forces 13 101 9 [1,5,0,8,4,0,7,0,0,2,0,3] [] Required := by
  refine priced 10002 [(874,p 0x64c5a8cae520e44831439882c518828c2),(194,p 0x64c5a8caa4a0e44831439882c518828c2),(97,p 0x64c5a8aa2420e3c631418c6),(291,p 0x19316a2a42103c631418c6),(292,p 0xc98b508420318c)] ?_
  decide +kernel

theorem step29228 : Forces 13 101 9 [1,5,0,0,4,8,7,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e210610828f2c418820c2),(1,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step62183 : Forces 13 101 10 [1,5,0,0,4,0,7,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step62184 : Forces 13 101 10 [1,5,9,0,4,0,7,8,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step62185 : Forces 13 101 10 [1,5,0,9,4,0,7,8,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step62186 : Forces 13 101 10 [1,5,0,0,4,9,7,8,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62187 : Forces 13 101 10 [1,5,0,0,4,0,7,8,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step114992 : Forces 13 101 11 [1,5,0,0,4,0,7,8,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step114993 : Forces 13 101 11 [1,5,10,0,4,0,7,8,0,2,9,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step114994 : Forces 13 101 11 [1,5,0,10,4,0,7,8,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step114995 : Forces 13 101 11 [1,5,0,0,4,10,7,8,0,2,9,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step114996 : Forces 13 101 11 [1,5,0,0,4,0,7,8,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62188 : Forces 13 101 10 [1,5,0,0,4,0,7,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step114992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114993⟩, step114994⟩, True.intro⟩, step114995⟩, True.intro⟩, True.intro⟩, step114996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29229 : Forces 13 101 9 [1,5,0,0,4,0,7,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step62183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62184⟩, step62185⟩, True.intro⟩, step62186⟩, True.intro⟩, True.intro⟩, step62187⟩, True.intro⟩, step62188⟩, True.intro⟩
  decide +kernel

theorem step29230 : Forces 13 101 9 [1,5,0,0,4,0,7,0,8,2,0,3] [] Required := by
  refine priced 10004 [(60,p 0x64c5a862d264b41ca90628f34518828c2),(60,p 0x64c5a862d25ca41ca90628f34518828c2),(60,p 0x64c5a862d25ca41ca90628f2c518828c2),(539,p 0x64c5a862d254a41c890628f2c518828c2),(179,p 0x64c5a862d254841c78e628d24318818c2),(539,p 0x64c5a862d254841c78e628b24318818c2),(180,p 0x64c5a862d254841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step29231 : Forces 13 101 9 [1,5,0,0,4,0,7,0,0,2,8,3] [] Required := by
  refine priced 16 [(1,p 0x1964a41c890628f2c518828c2),(2,p 0x1544841c78c628b1c318818c2),(1,p 0x2a890838d18c51618c6)] ?_
  decide +kernel

theorem step13406 : Forces 13 101 8 [1,5,0,0,4,0,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29226⟩, step29227⟩, True.intro⟩, step29228⟩, True.intro⟩, step29229⟩, step29230⟩, True.intro⟩, step29231⟩, True.intro⟩
  decide +kernel

theorem step29232 : Forces 13 101 9 [1,5,0,0,4,0,0,7,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step62189 : Forces 13 101 10 [1,5,8,0,4,0,0,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step62190 : Forces 13 101 10 [1,5,8,9,4,0,0,7,0,2,0,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step62191 : Forces 13 101 10 [1,5,8,0,4,9,0,7,0,2,0,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step62192 : Forces 13 101 10 [1,5,8,0,4,0,9,7,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x64c5a852523c63142108)] ?_
  decide +kernel

theorem step62193 : Forces 13 101 10 [1,5,8,0,4,0,0,7,9,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41754931489041862083102),(104,p 0x3262d4316918b41754931478e41862083102),(48,p 0x3262d4316918b41754831478e41862083102),(19,p 0x3262d4316918b41744831478e41852082902),(200,p 0x3262d4316918b41744831468c41852082902),(200,p 0x3262d4316918b41544831468c41852082902),(19,p 0x3262d4316916b41544831468c41852082902),(19,p 0x3262d4316916b41144731468a41852082902),(57,p 0x3262d4316916b41144731458a41842082102),(38,p 0x19316a18b49144731458a41842082102),(19,p 0xc98b51144631458a41842082102),(915,p 0x3262d444f18c5122106)] ?_
  decide +kernel

theorem step62194 : Forces 13 101 10 [1,5,8,0,4,0,0,7,0,2,9,3] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step29233 : Forces 13 101 9 [1,5,8,0,4,0,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step62189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62190⟩, True.intro⟩, step62191⟩, step62192⟩, True.intro⟩, step62193⟩, True.intro⟩, step62194⟩, True.intro⟩
  decide +kernel

theorem step29234 : Forces 13 101 9 [1,5,0,8,4,0,0,7,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step62195 : Forces 13 101 10 [1,5,0,0,4,8,0,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step114997 : Forces 13 101 11 [1,5,9,0,4,8,0,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step114998 : Forces 13 101 11 [1,5,9,10,4,8,0,7,0,2,0,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step114999 : Forces 13 101 11 [1,5,9,0,4,8,10,7,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x3262d454a4a068a41842082102),(3,p 0xc98b5152928162106)] ?_
  decide +kernel

theorem step115000 : Forces 13 101 11 [1,5,9,0,4,8,0,7,10,2,0,3] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step115001 : Forces 13 101 11 [1,5,9,0,4,8,0,7,0,2,10,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step62196 : Forces 13 101 10 [1,5,9,0,4,8,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114998⟩, True.intro⟩, True.intro⟩, step114999⟩, True.intro⟩, step115000⟩, True.intro⟩, step115001⟩, True.intro⟩
  decide +kernel

theorem step62197 : Forces 13 101 10 [1,5,0,9,4,8,0,7,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step62198 : Forces 13 101 10 [1,5,0,0,4,8,9,7,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62199 : Forces 13 101 10 [1,5,0,0,4,8,0,7,9,2,0,3] [] Required := by
  refine priced 10002 [(75,p 0x3262d4316918b41524e610728f34518828c2),(298,p 0x3262d4316918b41524e610728f2c518828c2),(75,p 0x3262d4316918b41324e610728f2c518828c2),(74,p 0x3262d4316918b41320e610728f2c518828c2),(299,p 0x3262d4316918b41320e610728d2c518828c2),(75,p 0x19316a18b49120e610728d2c518818c2),(149,p 0xc98b5111ce60e728d1c318818c2),(373,p 0xc98b5111ce60e728b1c318818c2),(149,p 0x64c5a878e730b1c318818c2),(75,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step62200 : Forces 13 101 10 [1,5,0,0,4,8,0,7,0,2,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step29235 : Forces 13 101 9 [1,5,0,0,4,8,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step62195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62196⟩, step62197⟩, True.intro⟩, True.intro⟩, step62198⟩, True.intro⟩, step62199⟩, True.intro⟩, step62200⟩, True.intro⟩
  decide +kernel

theorem step62201 : Forces 13 101 10 [1,5,0,0,4,0,8,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step62202 : Forces 13 101 10 [1,5,9,0,4,0,8,7,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step62203 : Forces 13 101 10 [1,5,0,9,4,0,8,7,0,2,0,3] [] Required := by
  refine priced 10003 [(526,p 0x3262d464c4a0524e448314418834518828c2),(527,p 0x3262d464b4a0524e44831439882c518828c2),(526,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step62204 : Forces 13 101 10 [1,5,0,0,4,9,8,7,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714931134518828c2),(2,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step62205 : Forces 13 101 10 [1,5,0,0,4,0,8,7,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step115002 : Forces 13 101 11 [1,5,0,0,4,0,8,7,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step115003 : Forces 13 101 11 [1,5,10,0,4,0,8,7,0,2,9,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step115004 : Forces 13 101 11 [1,5,0,10,4,0,8,7,0,2,9,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step115005 : Forces 13 101 11 [1,5,0,0,4,10,8,7,0,2,9,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step115006 : Forces 13 101 11 [1,5,0,0,4,0,8,7,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step62206 : Forces 13 101 10 [1,5,0,0,4,0,8,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step115002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115003⟩, step115004⟩, True.intro⟩, step115005⟩, True.intro⟩, True.intro⟩, step115006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29236 : Forces 13 101 9 [1,5,0,0,4,0,8,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step62201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62202⟩, step62203⟩, True.intro⟩, step62204⟩, True.intro⟩, True.intro⟩, step62205⟩, True.intro⟩, step62206⟩, True.intro⟩
  decide +kernel

theorem step29237 : Forces 13 101 9 [1,5,0,0,4,0,0,7,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step62207 : Forces 13 101 10 [1,5,0,0,4,0,0,7,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step62208 : Forces 13 101 10 [1,5,9,0,4,0,0,7,0,2,8,3] [] Required := by
  refine priced 9998 [(833,p 0xc98941544831468c41852082902),(556,p 0xa9294113463142108),(1111,p 0x113463142108)] ?_
  decide +kernel

theorem step62209 : Forces 13 101 10 [1,5,0,9,4,0,0,7,0,2,8,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step62210 : Forces 13 101 10 [1,5,0,0,4,9,0,7,0,2,8,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step270609 : Forces 13 101 13 [1,5,0,0,4,0,9,7,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step270610 : Forces 13 101 13 [1,5,12,0,4,0,9,7,0,2,8,3] [] Required := by
  refine priced 2 [(1,p 0x52523463142908)] ?_
  decide +kernel

theorem step270611 : Forces 13 101 13 [1,5,0,12,4,0,9,7,0,2,8,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step270612 : Forces 13 101 13 [1,5,0,0,4,12,9,7,0,2,8,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step270613 : Forces 13 101 13 [1,5,0,0,4,0,9,7,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step182853 : Forces 13 101 12 [1,5,0,0,4,0,9,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step270609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270610⟩, step270611⟩, True.intro⟩, step270612⟩, True.intro⟩, True.intro⟩, step270613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115007 : Forces 13 101 11 [1,5,0,0,4,0,9,7,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182853
  decide +kernel

theorem step62211 : Forces 13 101 10 [1,5,0,0,4,0,9,7,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step115007
  decide +kernel

theorem step62212 : Forces 13 101 10 [1,5,0,0,4,0,0,7,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29238 : Forces 13 101 9 [1,5,0,0,4,0,0,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step62207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62208⟩, step62209⟩, True.intro⟩, step62210⟩, step62211⟩, True.intro⟩, step62212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13407 : Forces 13 101 8 [1,5,0,0,4,0,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step29232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29233⟩, step29234⟩, True.intro⟩, step29235⟩, step29236⟩, True.intro⟩, step29237⟩, True.intro⟩, step29238⟩, True.intro⟩
  decide +kernel

theorem step13408 : Forces 13 101 8 [1,5,0,0,4,0,0,0,7,2,0,3] [] Required := by
  refine priced 9998 [(103,p 0xc98b50c5a4caea92628f34618830c2),(103,p 0xc98b50c5a4caaa92628f34618830c2),(103,p 0xc98b50c5a4caaa92628f34518828c2),(516,p 0xc98b50c5a4aa678e628d2c418820c2),(412,p 0xc98b50c5a4aa678e628d24318818c2),(309,p 0xc98b50c5a4aa278e628b24318818c2)] ?_
  decide +kernel

theorem step13409 : Forces 13 101 8 [1,5,0,0,4,0,0,0,0,2,7,3] [] Required := by
  refine priced 4 [(1,p 0x2a8a268c628b1c318818c2),(1,p 0x55144d18c51618c6)] ?_
  decide +kernel

theorem step6295 : Forces 13 101 7 [1,5,0,0,4,0,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step13402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13403⟩, step13404⟩, True.intro⟩, step13405⟩, step13406⟩, step13407⟩, step13408⟩, True.intro⟩, step13409⟩, True.intro⟩
  decide +kernel

theorem step2450 : Forces 13 101 6 [1,5,0,0,4,0,0,0,0,2,0,3] [] Required := by
  refine advance 0 2 ?_ step6295
  decide +kernel

theorem step2451 : Forces 13 101 6 [1,0,5,0,4,0,0,0,0,2,0,3] [] Required := by
  refine priced 40 [(3,p 0x19316a32caa890628d1883162882),(2,p 0x19316a2a9a278e628b14830e1882),(2,p 0x64c5a8aa289e398a10840e1882)] ?_
  decide +kernel

theorem step2452 : Forces 13 101 6 [1,0,0,5,4,0,0,0,0,2,0,3] [] Required := by
  refine priced 10001 [(638,p 0x19316a32cae89062883106962882),(159,p 0x19316a32aa289062883106962882),(192,p 0x19316a32aa278e62873105962882),(16,p 0x19316a3289e78c628631048a1082),(271,p 0xc98b51744f3c631438a1082),(175,p 0xc98b5111ce70a1082)] ?_
  decide +kernel

end Pure13L101
