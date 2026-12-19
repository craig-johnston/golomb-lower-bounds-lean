import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26589 : Forces 13 101 9 [1,4,0,0,0,2,0,7,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58007 : Forces 13 101 10 [1,4,8,0,0,2,0,7,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step58008 : Forces 13 101 10 [1,4,8,9,0,2,0,7,0,6,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step110260 : Forces 13 101 11 [1,4,8,0,9,2,0,7,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step110261 : Forces 13 101 11 [1,4,8,10,9,2,0,7,0,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step110262 : Forces 13 101 11 [1,4,8,0,9,2,10,7,0,6,0,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step110263 : Forces 13 101 11 [1,4,8,0,9,2,0,7,10,6,0,3] [] Required := by
  refine priced 9999 [(645,p 0x19316a18b48c5a0a94730939478c41862083102),(323,p 0x3262d431692241cc1ce51a2106),(322,p 0x3262d43c73982108)] ?_
  decide +kernel

theorem step110264 : Forces 13 101 11 [1,4,8,0,9,2,0,7,0,6,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step58009 : Forces 13 101 10 [1,4,8,0,9,2,0,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step110260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110261⟩, True.intro⟩, True.intro⟩, step110262⟩, True.intro⟩, step110263⟩, True.intro⟩, step110264⟩, True.intro⟩
  decide +kernel

theorem step58010 : Forces 13 101 10 [1,4,8,0,0,2,9,7,0,6,0,3] [] Required := by
  refine priced 10003 [(345,p 0x3262d464c4a05a4e29262689041872083902),(1724,p 0x3262d45494a06922106)] ?_
  decide +kernel

theorem step58011 : Forces 13 101 10 [1,4,8,0,0,2,0,7,9,6,0,3] [] Required := by
  refine priced 25 [(1,p 0x3262d4316918b41528e62668c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0xc96b50f1ce61a2108)] ?_
  decide +kernel

theorem step58012 : Forces 13 101 10 [1,4,8,0,0,2,0,7,0,6,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step26590 : Forces 13 101 9 [1,4,8,0,0,2,0,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step58007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58008⟩, step58009⟩, True.intro⟩, step58010⟩, True.intro⟩, step58011⟩, True.intro⟩, step58012⟩, True.intro⟩
  decide +kernel

theorem step58013 : Forces 13 101 10 [1,4,0,8,0,2,0,7,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58014 : Forces 13 101 10 [1,4,9,8,0,2,0,7,0,6,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step58015 : Forces 13 101 10 [1,4,0,8,9,2,0,7,0,6,0,3] [] Required := by
  refine priced 10001 [(149,p 0x3262d464c4a0c98730b39451c83c618830c2),(672,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step110265 : Forces 13 101 11 [1,4,0,8,0,2,9,7,0,6,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step110266 : Forces 13 101 11 [1,4,10,8,0,2,9,7,0,6,0,3] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step110267 : Forces 13 101 11 [1,4,0,8,10,2,9,7,0,6,0,3] [] Required := by
  refine collision 3 5 5 8 18 ?_
  decide +kernel

theorem step110268 : Forces 13 101 11 [1,4,0,8,0,2,9,7,10,6,0,3] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step110269 : Forces 13 101 11 [1,4,0,8,0,2,9,7,0,6,10,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step58016 : Forces 13 101 10 [1,4,0,8,0,2,9,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step110265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110266⟩, True.intro⟩, step110267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110268⟩, True.intro⟩, step110269⟩, True.intro⟩
  decide +kernel

theorem step58017 : Forces 13 101 10 [1,4,0,8,0,2,0,7,9,6,0,3] [] Required := by
  refine priced 10002 [(179,p 0x3262d4316918b41528e622414834618830c2),(178,p 0x3262d4316918b41524e622394834618830c2),(179,p 0x3262d4316918b41524e622394834418820c2),(714,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step110270 : Forces 13 101 11 [1,4,0,8,0,2,0,7,0,6,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110271 : Forces 13 101 11 [1,4,10,8,0,2,0,7,0,6,9,3] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step110272 : Forces 13 101 11 [1,4,0,8,10,2,0,7,0,6,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110273 : Forces 13 101 11 [1,4,0,8,0,2,10,7,0,6,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110274 : Forces 13 101 11 [1,4,0,8,0,2,0,7,10,6,9,3] [] Required := by
  refine priced 10003 [(556,p 0x1324e61e394824418820c2),(1111,p 0x1120e61e314824418820c2),(1111,p 0x294a)] ?_
  decide +kernel

theorem step58018 : Forces 13 101 10 [1,4,0,8,0,2,0,7,0,6,9,3] [] Required := by
  refine splitGap ?_ step110270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110271⟩, True.intro⟩, step110272⟩, True.intro⟩, step110273⟩, True.intro⟩, step110274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26591 : Forces 13 101 9 [1,4,0,8,0,2,0,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step58013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58014⟩, True.intro⟩, step58015⟩, True.intro⟩, step58016⟩, True.intro⟩, step58017⟩, True.intro⟩, step58018⟩, True.intro⟩
  decide +kernel

theorem step58019 : Forces 13 101 10 [1,4,0,0,8,2,0,7,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step177152 : Forces 13 101 12 [1,4,9,0,8,2,0,7,0,6,0,3] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step177153 : Forces 13 101 12 [1,4,9,11,8,2,0,7,0,6,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step177154 : Forces 13 101 12 [1,4,9,0,8,2,11,7,0,6,0,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step177155 : Forces 13 101 12 [1,4,9,0,8,2,0,7,11,6,0,3] [] Required := by
  refine priced 9998 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0x3262d43c73982108)] ?_
  decide +kernel

theorem step177156 : Forces 13 101 12 [1,4,9,0,8,2,0,7,0,6,11,3] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step110275 : Forces 13 101 11 [1,4,9,0,8,2,0,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step177152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177153⟩, True.intro⟩, True.intro⟩, step177154⟩, True.intro⟩, step177155⟩, True.intro⟩, step177156⟩, True.intro⟩
  decide +kernel

theorem step58020 : Forces 13 101 10 [1,4,9,0,8,2,0,7,0,6,0,3] [] Required := by
  refine advance 4 6 ?_ step110275
  decide +kernel

theorem step58021 : Forces 13 101 10 [1,4,0,9,8,2,0,7,0,6,0,3] [] Required := by
  refine priced 10001 [(149,p 0x3262d464c4a0c98730b39451c83c618830c2),(672,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step58022 : Forces 13 101 10 [1,4,0,0,8,2,9,7,0,6,0,3] [] Required := by
  refine priced 10002 [(200,p 0x3262d464c4a0624e31261492913c718838c2),(333,p 0x19316a325250292712930f24418820c2),(234,p 0x64c5a8a92940d24418820c2),(900,p 0x64c5a8a92940924318818c2),(1066,p 0xb5ac2108)] ?_
  decide +kernel

theorem step58023 : Forces 13 101 10 [1,4,0,0,8,2,0,7,9,6,0,3] [] Required := by
  refine priced 10002 [(580,p 0x3262d4316918b41528e612728f34618830c2),(145,p 0x19316a18b49120e60e728d1c318818c2),(579,p 0xc98b50f1ce60e728d1c318818c2),(290,p 0x64c5a878e73091c318818c2)] ?_
  decide +kernel

theorem step177157 : Forces 13 101 12 [1,4,0,0,8,2,0,7,0,6,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step177158 : Forces 13 101 12 [1,4,11,0,8,2,0,7,0,6,9,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step177159 : Forces 13 101 12 [1,4,0,11,8,2,0,7,0,6,9,3] [] Required := by
  refine priced 9998 [(556,p 0x64c4a0a94730939441c834618830c2),(277,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step177160 : Forces 13 101 12 [1,4,0,0,8,2,11,7,0,6,9,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step177161 : Forces 13 101 12 [1,4,0,0,8,2,0,7,11,6,9,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step110276 : Forces 13 101 11 [1,4,0,0,8,2,0,7,0,6,9,3] [] Required := by
  refine splitGap ?_ step177157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177158⟩, step177159⟩, True.intro⟩, True.intro⟩, step177160⟩, True.intro⟩, step177161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58024 : Forces 13 101 10 [1,4,0,0,8,2,0,7,0,6,9,3] [] Required := by
  refine advance 4 6 ?_ step110276
  decide +kernel

theorem step26592 : Forces 13 101 9 [1,4,0,0,8,2,0,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step58019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58020⟩, step58021⟩, True.intro⟩, True.intro⟩, step58022⟩, True.intro⟩, step58023⟩, True.intro⟩, step58024⟩, True.intro⟩
  decide +kernel

theorem step58025 : Forces 13 101 10 [1,4,0,0,0,2,8,7,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step58026 : Forces 13 101 10 [1,4,9,0,0,2,8,7,0,6,0,3] [] Required := by
  refine priced 10003 [(345,p 0x3262d464c4a05a4e29262689041872083902),(1724,p 0x3262d45494a06922106)] ?_
  decide +kernel

theorem step58027 : Forces 13 101 10 [1,4,0,9,0,2,8,7,0,6,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d464a4a04a4e252622394824418820c2),(167,p 0x3262d464a4a04a4e25261e314824418820c2),(667,p 0xc98b51525281e314824418820c2),(1333,p 0x5ad6)] ?_
  decide +kernel

theorem step58028 : Forces 13 101 10 [1,4,0,0,9,2,8,7,0,6,0,3] [] Required := by
  refine priced 10002 [(200,p 0x3262d464c4a0624e31261492913c718838c2),(333,p 0x19316a325250292712930f24418820c2),(234,p 0x64c5a8a92940d24418820c2),(900,p 0x64c5a8a92940924318818c2),(1066,p 0xb5ac2108)] ?_
  decide +kernel

theorem step58029 : Forces 13 101 10 [1,4,0,0,0,2,8,7,9,6,0,3] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step58030 : Forces 13 101 10 [1,4,0,0,0,2,8,7,0,6,9,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step26593 : Forces 13 101 9 [1,4,0,0,0,2,8,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step58025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58026⟩, step58027⟩, step58028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58029⟩, True.intro⟩, step58030⟩, True.intro⟩
  decide +kernel

theorem step26594 : Forces 13 101 9 [1,4,0,0,0,2,0,7,8,6,0,3] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d231682a51cc4cf34618830c2),(694,p 0x64c5a862d231682641cc3cd24418820c2),(104,p 0x19316a2241cc34b1c318818c2),(35,p 0x19316a2239cc34b1c318818c2),(104,p 0x19316a2239cc3491c318818c2),(35,p 0x3262d43491c318818c2)] ?_
  decide +kernel

theorem step58031 : Forces 13 101 10 [1,4,0,0,0,2,0,7,0,6,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58032 : Forces 13 101 10 [1,4,9,0,0,2,0,7,0,6,8,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step110277 : Forces 13 101 11 [1,4,0,9,0,2,0,7,0,6,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110278 : Forces 13 101 11 [1,4,10,9,0,2,0,7,0,6,8,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step355002 : Forces 13 101 14 [1,4,0,9,10,2,0,7,0,6,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step355003 : Forces 13 101 14 [1,4,13,9,10,2,0,7,0,6,8,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step355004 : Forces 13 101 14 [1,4,0,9,10,2,13,7,0,6,8,3] [] Required := by
  refine priced 3 [(1,p 0x2a4a501c318818c2)] ?_
  decide +kernel

theorem step355005 : Forces 13 101 14 [1,4,0,9,10,2,0,7,13,6,8,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step265078 : Forces 13 101 13 [1,4,0,9,10,2,0,7,0,6,8,3] [] Required := by
  refine splitGap ?_ step355002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355004⟩, True.intro⟩, step355005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177162 : Forces 13 101 12 [1,4,0,9,10,2,0,7,0,6,8,3] [] Required := by
  refine advance 4 6 ?_ step265078
  decide +kernel

theorem step110279 : Forces 13 101 11 [1,4,0,9,10,2,0,7,0,6,8,3] [] Required := by
  refine advance 10 12 ?_ step177162
  decide +kernel

theorem step110280 : Forces 13 101 11 [1,4,0,9,0,2,10,7,0,6,8,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step110281 : Forces 13 101 11 [1,4,0,9,0,2,0,7,10,6,8,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step58033 : Forces 13 101 10 [1,4,0,9,0,2,0,7,0,6,8,3] [] Required := by
  refine splitGap ?_ step110277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110278⟩, True.intro⟩, step110279⟩, True.intro⟩, step110280⟩, True.intro⟩, step110281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58034 : Forces 13 101 10 [1,4,0,0,9,2,0,7,0,6,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step58035 : Forces 13 101 10 [1,4,0,0,0,2,9,7,0,6,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step58036 : Forces 13 101 10 [1,4,0,0,0,2,0,7,9,6,8,3] [] Required := by
  refine priced 99 [(12,p 0x2641cc3cd24418820c2),(3,p 0x2241cc3cd1c318818c2),(6,p 0x1e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step26595 : Forces 13 101 9 [1,4,0,0,0,2,0,7,0,6,8,3] [] Required := by
  refine splitGap ?_ step58031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58032⟩, step58033⟩, step58034⟩, True.intro⟩, step58035⟩, True.intro⟩, step58036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12055 : Forces 13 101 8 [1,4,0,0,0,2,0,7,0,6,0,3] [] Required := by
  refine splitGap ?_ step26589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26590⟩, step26591⟩, step26592⟩, True.intro⟩, step26593⟩, True.intro⟩, step26594⟩, True.intro⟩, step26595⟩, True.intro⟩
  decide +kernel

theorem step12056 : Forces 13 101 8 [1,4,0,0,0,2,0,0,7,6,0,3] [] Required := by
  refine priced 10005 [(233,p 0xc98b50c5a4caa51cc4cf34618830c2),(465,p 0xc98b50c5a4aa641cc3cd24418820c2),(407,p 0xc98b50c5a4aa241cc3cd24418820c2),(407,p 0xc98b50c5a4aa241cc3cd24318818c2),(116,p 0x64c5a889e39cc3c91c318818c2)] ?_
  decide +kernel

theorem step26596 : Forces 13 101 9 [1,4,0,0,0,2,0,0,0,6,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26597 : Forces 13 101 9 [1,4,8,0,0,2,0,0,0,6,7,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step58037 : Forces 13 101 10 [1,4,0,8,0,2,0,0,0,6,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58038 : Forces 13 101 10 [1,4,9,8,0,2,0,0,0,6,7,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step58039 : Forces 13 101 10 [1,4,0,8,9,2,0,0,0,6,7,3] [] Required := by
  refine priced 4 [(1,p 0x2a89e39cc1c318818c2),(1,p 0x4d13c739818c6),(1,p 0x264210)] ?_
  decide +kernel

theorem step265079 : Forces 13 101 13 [1,4,0,8,0,2,9,0,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step265080 : Forces 13 101 13 [1,4,12,8,0,2,9,0,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step265081 : Forces 13 101 13 [1,4,0,8,12,2,9,0,0,6,7,3] [] Required := by
  refine priced 4 [(1,p 0x174c841c420c24318818c2)] ?_
  decide +kernel

theorem step406853 : Forces 13 101 15 [1,4,0,8,0,2,9,12,0,6,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step406854 : Forces 13 101 15 [1,4,14,8,0,2,9,12,0,6,7,3] [] Required := by
  refine priced 5 [(1,p 0x1725281e3148)] ?_
  decide +kernel

theorem step406855 : Forces 13 101 15 [1,4,0,8,14,2,9,12,0,6,7,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step433368 : Forces 13 101 16 [1,4,0,8,0,2,9,12,14,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433369 : Forces 13 101 16 [1,4,15,8,0,2,9,12,14,6,7,3] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step433370 : Forces 13 101 16 [1,4,0,8,15,2,9,12,14,6,7,3] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step406856 : Forces 13 101 15 [1,4,0,8,0,2,9,12,14,6,7,3] [] Required := by
  refine splitGap ?_ step433368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433369⟩, True.intro⟩, step433370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355006 : Forces 13 101 14 [1,4,0,8,0,2,9,12,0,6,7,3] [] Required := by
  refine splitGap ?_ step406853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406854⟩, True.intro⟩, step406855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265082 : Forces 13 101 13 [1,4,0,8,0,2,9,12,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step355006
  decide +kernel

theorem step265083 : Forces 13 101 13 [1,4,0,8,0,2,9,0,12,6,7,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step177163 : Forces 13 101 12 [1,4,0,8,0,2,9,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step265079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265080⟩, True.intro⟩, step265081⟩, True.intro⟩, True.intro⟩, step265082⟩, step265083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110282 : Forces 13 101 11 [1,4,0,8,0,2,9,0,0,6,7,3] [] Required := by
  refine advance 5 7 ?_ step177163
  decide +kernel

theorem step58040 : Forces 13 101 10 [1,4,0,8,0,2,9,0,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step110282
  decide +kernel

theorem step177164 : Forces 13 101 12 [1,4,0,8,0,2,0,9,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177165 : Forces 13 101 12 [1,4,11,8,0,2,0,9,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step177166 : Forces 13 101 12 [1,4,0,8,11,2,0,9,0,6,7,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step177167 : Forces 13 101 12 [1,4,0,8,0,2,11,9,0,6,7,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step177168 : Forces 13 101 12 [1,4,0,8,0,2,0,9,11,6,7,3] [] Required := by
  refine priced 10 [(1,p 0x1120e61e314824418820c2),(1,p 0x1120e61e314824318818c2)] ?_
  decide +kernel

theorem step110283 : Forces 13 101 11 [1,4,0,8,0,2,0,9,0,6,7,3] [] Required := by
  refine splitGap ?_ step177164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177165⟩, True.intro⟩, step177166⟩, True.intro⟩, step177167⟩, True.intro⟩, step177168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58041 : Forces 13 101 10 [1,4,0,8,0,2,0,9,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step110283
  decide +kernel

theorem step58042 : Forces 13 101 10 [1,4,0,8,0,2,0,0,9,6,7,3] [] Required := by
  refine priced 10002 [(278,p 0x5d320e61e314824418820c2),(972,p 0x5d120e61e314824418820c2),(278,p 0x4d120e61e314824418820c2),(139,p 0x4cf1ce61e314824418820c2),(833,p 0x113c7398314a)] ?_
  decide +kernel

theorem step26598 : Forces 13 101 9 [1,4,0,8,0,2,0,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step58037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58038⟩, True.intro⟩, step58039⟩, True.intro⟩, step58040⟩, step58041⟩, step58042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26599 : Forces 13 101 9 [1,4,0,0,8,2,0,0,0,6,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step26600 : Forces 13 101 9 [1,4,0,0,0,2,8,0,0,6,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step58043 : Forces 13 101 10 [1,4,0,0,0,2,0,8,0,6,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58044 : Forces 13 101 10 [1,4,9,0,0,2,0,8,0,6,7,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step177169 : Forces 13 101 12 [1,4,0,9,0,2,0,8,0,6,7,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177170 : Forces 13 101 12 [1,4,11,9,0,2,0,8,0,6,7,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step177171 : Forces 13 101 12 [1,4,0,9,11,2,0,8,0,6,7,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step177172 : Forces 13 101 12 [1,4,0,9,0,2,11,8,0,6,7,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step177173 : Forces 13 101 12 [1,4,0,9,0,2,0,8,11,6,7,3] [] Required := by
  refine priced 10 [(1,p 0x1120e61e314824418820c2),(1,p 0x1120e61e314824318818c2)] ?_
  decide +kernel

theorem step110284 : Forces 13 101 11 [1,4,0,9,0,2,0,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step177169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177170⟩, True.intro⟩, step177171⟩, True.intro⟩, step177172⟩, True.intro⟩, step177173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58045 : Forces 13 101 10 [1,4,0,9,0,2,0,8,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step110284
  decide +kernel

theorem step265084 : Forces 13 101 13 [1,4,0,0,9,2,0,8,0,6,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step265085 : Forces 13 101 13 [1,4,12,0,9,2,0,8,0,6,7,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step406857 : Forces 13 101 15 [1,4,0,12,9,2,0,8,0,6,7,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step433371 : Forces 13 101 16 [1,4,14,12,9,2,0,8,0,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433372 : Forces 13 101 16 [1,4,14,12,9,2,15,8,0,6,7,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step433373 : Forces 13 101 16 [1,4,14,12,9,2,0,8,15,6,7,3] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step406858 : Forces 13 101 15 [1,4,14,12,9,2,0,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step433371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433372⟩, True.intro⟩, step433373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406859 : Forces 13 101 15 [1,4,0,12,9,2,14,8,0,6,7,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step433374 : Forces 13 101 16 [1,4,0,12,9,2,0,8,14,6,7,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step433375 : Forces 13 101 16 [1,4,15,12,9,2,0,8,14,6,7,3] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step433376 : Forces 13 101 16 [1,4,0,12,9,2,15,8,14,6,7,3] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step406860 : Forces 13 101 15 [1,4,0,12,9,2,0,8,14,6,7,3] [] Required := by
  refine splitGap ?_ step433374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355007 : Forces 13 101 14 [1,4,0,12,9,2,0,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step406857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406859⟩, True.intro⟩, step406860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265086 : Forces 13 101 13 [1,4,0,12,9,2,0,8,0,6,7,3] [] Required := by
  refine advance 9 11 ?_ step355007
  decide +kernel

theorem step265087 : Forces 13 101 13 [1,4,0,0,9,2,12,8,0,6,7,3] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step265088 : Forces 13 101 13 [1,4,0,0,9,2,0,8,12,6,7,3] [] Required := by
  refine priced 5 [(1,p 0x1120e60e728d24318818c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step177174 : Forces 13 101 12 [1,4,0,0,9,2,0,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step265084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265085⟩, step265086⟩, True.intro⟩, True.intro⟩, step265087⟩, True.intro⟩, step265088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110285 : Forces 13 101 11 [1,4,0,0,9,2,0,8,0,6,7,3] [] Required := by
  refine advance 4 6 ?_ step177174
  decide +kernel

theorem step58046 : Forces 13 101 10 [1,4,0,0,9,2,0,8,0,6,7,3] [] Required := by
  refine advance 10 12 ?_ step110285
  decide +kernel

theorem step58047 : Forces 13 101 10 [1,4,0,0,0,2,9,8,0,6,7,3] [] Required := by
  refine priced 8 [(1,p 0x2a4a503491c318818c2),(1,p 0x52523491c318818c2),(1,p 0xa4a469218c6),(1,p 0x94a469218c6),(4,p 0x2108)] ?_
  decide +kernel

theorem step58048 : Forces 13 101 10 [1,4,0,0,0,2,0,8,9,6,7,3] [] Required := by
  refine priced 99 [(12,p 0x2641cc3cd24418820c2),(3,p 0x2241cc3cd1c318818c2),(6,p 0x1e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step26601 : Forces 13 101 9 [1,4,0,0,0,2,0,8,0,6,7,3] [] Required := by
  refine splitGap ?_ step58043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58044⟩, step58045⟩, step58046⟩, True.intro⟩, step58047⟩, True.intro⟩, step58048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26602 : Forces 13 101 9 [1,4,0,0,0,2,0,0,8,6,7,3] [] Required := by
  refine priced 9999 [(682,p 0xaa641cc3cd24418820c2),(227,p 0xaa241cc3cd24418820c2),(682,p 0xaa241cc3cd24318818c2),(227,p 0xaa239cc3cd24318818c2),(227,p 0x99e39cc34d24318818c2)] ?_
  decide +kernel

theorem step12057 : Forces 13 101 8 [1,4,0,0,0,2,0,0,0,6,7,3] [] Required := by
  refine splitGap ?_ step26596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26597⟩, step26598⟩, step26599⟩, True.intro⟩, step26600⟩, step26601⟩, step26602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12058 : Forces 13 101 8 [1,4,0,0,0,2,0,0,0,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26603 : Forces 13 101 9 [1,4,7,0,0,2,0,0,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62278a41852082902),(1,p 0x6594d320e61e68841842082102),(1,p 0x6534d11ce61a2908)] ?_
  decide +kernel

theorem step26604 : Forces 13 101 9 [1,4,7,8,0,2,0,0,0,0,6,3] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step26605 : Forces 13 101 9 [1,4,7,0,8,2,0,0,0,0,6,3] [] Required := by
  refine priced 9998 [(769,p 0x32cb2992730839468c41862083102),(769,p 0x194d13c73982108),(385,p 0xba689e39cc),(769,p 0x2689e39cc),(385,p 0x264210)] ?_
  decide +kernel

theorem step26606 : Forces 13 101 9 [1,4,7,0,0,2,8,0,0,0,6,3] [] Required := by
  refine priced 1 [(1,p 0x5532108162108)] ?_
  decide +kernel

theorem step110286 : Forces 13 101 11 [1,4,7,0,0,2,0,8,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step110287 : Forces 13 101 11 [1,4,7,10,0,2,0,8,0,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step110288 : Forces 13 101 11 [1,4,7,0,10,2,0,8,0,0,6,3] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step110289 : Forces 13 101 11 [1,4,7,0,0,2,10,8,0,0,6,3] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step355008 : Forces 13 101 14 [1,4,7,0,0,2,0,8,10,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step406861 : Forces 13 101 15 [1,4,7,13,0,2,0,8,10,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step433377 : Forces 13 101 16 [1,4,7,13,14,2,0,8,10,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step433378 : Forces 13 101 16 [1,4,7,13,14,2,15,8,10,0,6,3] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step433379 : Forces 13 101 16 [1,4,7,13,14,2,0,8,10,15,6,3] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step406862 : Forces 13 101 15 [1,4,7,13,14,2,0,8,10,0,6,3] [] Required := by
  refine splitGap ?_ step433377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433378⟩, True.intro⟩, True.intro⟩, step433379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406863 : Forces 13 101 15 [1,4,7,13,0,2,14,8,10,0,6,3] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step406864 : Forces 13 101 15 [1,4,7,13,0,2,0,8,10,14,6,3] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step355009 : Forces 13 101 14 [1,4,7,13,0,2,0,8,10,0,6,3] [] Required := by
  refine splitGap ?_ step406861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406862⟩, True.intro⟩, step406863⟩, True.intro⟩, True.intro⟩, step406864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355010 : Forces 13 101 14 [1,4,7,0,13,2,0,8,10,0,6,3] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520992730839468c41862083102),(3,p 0x5a943c73982108),(1,p 0x52943c73982108)] ?_
  decide +kernel

theorem step355011 : Forces 13 101 14 [1,4,7,0,0,2,13,8,10,0,6,3] [] Required := by
  refine priced 4 [(1,p 0x18a50d24420c2104),(1,p 0x294a1a2108)] ?_
  decide +kernel

theorem step406865 : Forces 13 101 15 [1,4,7,0,0,2,0,8,10,13,6,3] [14] Required := by
  refine priced 18 [(1,p 0x1324e62278a41852082902),(1,p 0x1320e61e68841842082102),(1,p 0x111ce61a2908)] ?_
  decide +kernel

theorem step433380 : Forces 13 101 16 [1,4,7,14,0,2,0,8,10,13,6,3] [15] Required := by
  refine priced 18 [(1,p 0x99273111ca40a51852882942),(1,p 0x1320e61e3148),(1,p 0x111ce61a2948)] ?_
  decide +kernel

theorem step433381 : Forces 13 101 16 [1,4,7,14,15,2,0,8,10,13,6,3] [] Required := by
  refine collision 3 5 8 11 29 ?_
  decide +kernel

theorem step433382 : Forces 13 101 16 [1,4,7,14,0,2,15,8,10,13,6,3] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step406866 : Forces 13 101 15 [1,4,7,14,0,2,0,8,10,13,6,3] [] Required := by
  refine splitGap ?_ step433380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433381⟩, True.intro⟩, step433382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406867 : Forces 13 101 15 [1,4,7,0,14,2,0,8,10,13,6,3] [] Required := by
  refine priced 2 [(1,p 0x3c73982108)] ?_
  decide +kernel

theorem step406868 : Forces 13 101 15 [1,4,7,0,0,2,14,8,10,13,6,3] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step355012 : Forces 13 101 14 [1,4,7,0,0,2,0,8,10,13,6,3] [] Required := by
  refine splitGap ?_ step406865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406866⟩, step406867⟩, True.intro⟩, step406868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265089 : Forces 13 101 13 [1,4,7,0,0,2,0,8,10,0,6,3] [] Required := by
  refine splitGap ?_ step355008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355009⟩, step355010⟩, True.intro⟩, step355011⟩, True.intro⟩, True.intro⟩, step355012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177175 : Forces 13 101 12 [1,4,7,0,0,2,0,8,10,0,6,3] [] Required := by
  refine advance 0 3 ?_ step265089
  decide +kernel

theorem step110290 : Forces 13 101 11 [1,4,7,0,0,2,0,8,10,0,6,3] [] Required := by
  refine advance 1 3 ?_ step177175
  decide +kernel

theorem step110291 : Forces 13 101 11 [1,4,7,0,0,2,0,8,0,10,6,3] [] Required := by
  refine priced 2 [(1,p 0x264a503c73986922106)] ?_
  decide +kernel

theorem step58049 : Forces 13 101 10 [1,4,7,0,0,2,0,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step110286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110287⟩, step110288⟩, True.intro⟩, step110289⟩, True.intro⟩, step110290⟩, step110291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26607 : Forces 13 101 9 [1,4,7,0,0,2,0,8,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58049
  decide +kernel

theorem step110292 : Forces 13 101 11 [1,4,7,0,0,2,0,0,8,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step110293 : Forces 13 101 11 [1,4,7,10,0,2,0,0,8,0,6,3] [] Required := by
  refine priced 10004 [(556,p 0x1931492e992730f18a40c51862883142),(833,p 0xc94a4933c7398314a),(2222,p 0x14a5113c7398294a),(1667,p 0x4210)] ?_
  decide +kernel

theorem step110294 : Forces 13 101 11 [1,4,7,0,10,2,0,0,8,0,6,3] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step110295 : Forces 13 101 11 [1,4,7,0,0,2,10,0,8,0,6,3] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step355013 : Forces 13 101 14 [1,4,7,0,0,2,0,10,8,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step406869 : Forces 13 101 15 [1,4,7,13,0,2,0,10,8,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step433383 : Forces 13 101 16 [1,4,7,13,14,2,0,10,8,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step433384 : Forces 13 101 16 [1,4,7,13,14,2,15,10,8,0,6,3] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step433385 : Forces 13 101 16 [1,4,7,13,14,2,0,10,8,15,6,3] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step406870 : Forces 13 101 15 [1,4,7,13,14,2,0,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step433383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433384⟩, True.intro⟩, True.intro⟩, step433385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406871 : Forces 13 101 15 [1,4,7,13,0,2,14,10,8,0,6,3] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step406872 : Forces 13 101 15 [1,4,7,13,0,2,0,10,8,14,6,3] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step355014 : Forces 13 101 14 [1,4,7,13,0,2,0,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step406869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406870⟩, True.intro⟩, step406871⟩, True.intro⟩, True.intro⟩, step406872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355015 : Forces 13 101 14 [1,4,7,0,13,2,0,10,8,0,6,3] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520992730839468c41862083102),(4,p 0x52943c73982108)] ?_
  decide +kernel

theorem step355016 : Forces 13 101 14 [1,4,7,0,0,2,13,10,8,0,6,3] [] Required := by
  refine priced 10001 [(1667,p 0x64a5246922106),(3333,p 0x294a1a2108)] ?_
  decide +kernel

theorem step355017 : Forces 13 101 14 [1,4,7,0,0,2,0,10,8,13,6,3] [] Required := by
  refine priced 2 [(1,p 0x3c73986922106)] ?_
  decide +kernel

theorem step265090 : Forces 13 101 13 [1,4,7,0,0,2,0,10,8,0,6,3] [] Required := by
  refine splitGap ?_ step355013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355014⟩, step355015⟩, True.intro⟩, step355016⟩, True.intro⟩, True.intro⟩, step355017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177176 : Forces 13 101 12 [1,4,7,0,0,2,0,10,8,0,6,3] [] Required := by
  refine advance 0 3 ?_ step265090
  decide +kernel

theorem step110296 : Forces 13 101 11 [1,4,7,0,0,2,0,10,8,0,6,3] [] Required := by
  refine advance 1 3 ?_ step177176
  decide +kernel

theorem step110297 : Forces 13 101 11 [1,4,7,0,0,2,0,0,8,10,6,3] [] Required := by
  refine priced 2 [(1,p 0x133c73986922106)] ?_
  decide +kernel

theorem step58050 : Forces 13 101 10 [1,4,7,0,0,2,0,0,8,0,6,3] [] Required := by
  refine splitGap ?_ step110292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110293⟩, step110294⟩, True.intro⟩, step110295⟩, step110296⟩, True.intro⟩, step110297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26608 : Forces 13 101 9 [1,4,7,0,0,2,0,0,8,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58050
  decide +kernel

theorem step26609 : Forces 13 101 9 [1,4,7,0,0,2,0,0,0,8,6,3] [] Required := by
  refine priced 9999 [(769,p 0x195d120e61e68841842082102),(769,p 0x5533c73986922106),(1539,p 0x4d13c73986922106),(769,p 0x1344f1ce61a2108)] ?_
  decide +kernel

theorem step12059 : Forces 13 101 8 [1,4,7,0,0,2,0,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step26603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26604⟩, step26605⟩, True.intro⟩, step26606⟩, step26607⟩, step26608⟩, step26609⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
