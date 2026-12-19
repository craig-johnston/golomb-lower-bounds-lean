import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34781 : Forces 13 101 9 [1,4,0,3,0,0,0,6,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step34782 : Forces 13 101 9 [1,4,8,3,0,0,0,6,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step34783 : Forces 13 101 9 [1,4,0,3,8,0,0,6,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step74260 : Forces 13 101 10 [1,4,0,3,0,8,0,6,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74261 : Forces 13 101 10 [1,4,9,3,0,8,0,6,7,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step74262 : Forces 13 101 10 [1,4,0,3,9,8,0,6,7,0,0,2] [] Required := by
  refine priced 9998 [(167,p 0x32c98a48c520c94730939449c834618830c2),(666,p 0x32c98a48c520a92730939439c834618830c2),(1167,p 0x325294)] ?_
  decide +kernel

theorem step74263 : Forces 13 101 10 [1,4,0,3,0,8,9,6,7,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step74264 : Forces 13 101 10 [1,4,0,3,0,8,0,6,7,9,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step133962 : Forces 13 101 11 [1,4,0,3,0,8,0,6,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133963 : Forces 13 101 11 [1,4,10,3,0,8,0,6,7,0,9,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step133964 : Forces 13 101 11 [1,4,0,3,10,8,0,6,7,0,9,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step302241 : Forces 13 101 13 [1,4,0,3,0,8,10,6,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302242 : Forces 13 101 13 [1,4,12,3,0,8,10,6,7,0,9,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step302243 : Forces 13 101 13 [1,4,0,3,12,8,10,6,7,0,9,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step302244 : Forces 13 101 13 [1,4,0,3,0,8,10,6,7,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step209953 : Forces 13 101 12 [1,4,0,3,0,8,10,6,7,0,9,2] [] Required := by
  refine splitGap ?_ step302241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302242⟩, True.intro⟩, step302243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133965 : Forces 13 101 11 [1,4,0,3,0,8,10,6,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step209953
  decide +kernel

theorem step133966 : Forces 13 101 11 [1,4,0,3,0,8,0,6,7,10,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834518828c2),(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step74265 : Forces 13 101 10 [1,4,0,3,0,8,0,6,7,0,9,2] [] Required := by
  refine splitGap ?_ step133962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133963⟩, True.intro⟩, step133964⟩, True.intro⟩, step133965⟩, True.intro⟩, True.intro⟩, step133966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34784 : Forces 13 101 9 [1,4,0,3,0,8,0,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step74260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74261⟩, True.intro⟩, step74262⟩, True.intro⟩, step74263⟩, True.intro⟩, True.intro⟩, step74264⟩, step74265⟩, True.intro⟩
  decide +kernel

theorem step74266 : Forces 13 101 10 [1,4,0,3,0,0,8,6,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step74267 : Forces 13 101 10 [1,4,9,3,0,0,8,6,7,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step74268 : Forces 13 101 10 [1,4,0,3,9,0,8,6,7,0,0,2] [] Required := by
  refine priced 10006 [(127,p 0x32c98a48c520628e549314498844718838c2),(632,p 0x32c98a48c520528e4c831439882c518828c2),(254,p 0x32c98a48a520528e4c731431882c518828c2)] ?_
  decide +kernel

theorem step74269 : Forces 13 101 10 [1,4,0,3,0,9,8,6,7,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step74270 : Forces 13 101 10 [1,4,0,3,0,0,8,6,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step133967 : Forces 13 101 11 [1,4,0,3,0,0,8,6,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step133968 : Forces 13 101 11 [1,4,10,3,0,0,8,6,7,0,9,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step133969 : Forces 13 101 11 [1,4,0,3,10,0,8,6,7,0,9,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step302245 : Forces 13 101 13 [1,4,0,3,0,10,8,6,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302246 : Forces 13 101 13 [1,4,12,3,0,10,8,6,7,0,9,2] [] Required := by
  refine priced 10001 [(1429,p 0x192949162948),(2857,p 0x294a162948),(1428,p 0xa528294a)] ?_
  decide +kernel

theorem step302247 : Forces 13 101 13 [1,4,0,3,12,10,8,6,7,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step302248 : Forces 13 101 13 [1,4,0,3,0,10,8,6,7,12,9,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step209954 : Forces 13 101 12 [1,4,0,3,0,10,8,6,7,0,9,2] [] Required := by
  refine splitGap ?_ step302245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302246⟩, True.intro⟩, step302247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133970 : Forces 13 101 11 [1,4,0,3,0,10,8,6,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step209954
  decide +kernel

theorem step133971 : Forces 13 101 11 [1,4,0,3,0,0,8,6,7,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step74271 : Forces 13 101 10 [1,4,0,3,0,0,8,6,7,0,9,2] [] Required := by
  refine splitGap ?_ step133967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133968⟩, True.intro⟩, step133969⟩, step133970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34785 : Forces 13 101 9 [1,4,0,3,0,0,8,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step74266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74267⟩, True.intro⟩, step74268⟩, step74269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74270⟩, step74271⟩, True.intro⟩
  decide +kernel

theorem step34786 : Forces 13 101 9 [1,4,0,3,0,0,0,6,7,8,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step74272 : Forces 13 101 10 [1,4,0,3,0,0,0,6,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step74273 : Forces 13 101 10 [1,4,9,3,0,0,0,6,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step74274 : Forces 13 101 10 [1,4,0,3,9,0,0,6,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step209955 : Forces 13 101 12 [1,4,0,3,0,9,0,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209956 : Forces 13 101 12 [1,4,11,3,0,9,0,6,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48a520992730d18a40a51852882942),(1,p 0xa94a4911ce6162948)] ?_
  decide +kernel

theorem step209957 : Forces 13 101 12 [1,4,0,3,11,9,0,6,7,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step302249 : Forces 13 101 13 [1,4,0,3,0,9,11,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302250 : Forces 13 101 13 [1,4,12,3,0,9,11,6,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step302251 : Forces 13 101 13 [1,4,0,3,12,9,11,6,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step302252 : Forces 13 101 13 [1,4,0,3,0,9,11,6,7,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step209958 : Forces 13 101 12 [1,4,0,3,0,9,11,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step302249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302250⟩, True.intro⟩, step302251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209959 : Forces 13 101 12 [1,4,0,3,0,9,0,6,7,11,8,2] [] Required := by
  refine priced 9 [(1,p 0x1524e61e39482c518828c2)] ?_
  decide +kernel

theorem step133972 : Forces 13 101 11 [1,4,0,3,0,9,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step209955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209956⟩, True.intro⟩, step209957⟩, True.intro⟩, step209958⟩, True.intro⟩, True.intro⟩, step209959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74275 : Forces 13 101 10 [1,4,0,3,0,9,0,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133972
  decide +kernel

theorem step209960 : Forces 13 101 12 [1,4,0,3,0,0,9,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step209961 : Forces 13 101 12 [1,4,11,3,0,0,9,6,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step209962 : Forces 13 101 12 [1,4,0,3,11,0,9,6,7,0,8,2] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520528e4c831441882c518828c2),(278,p 0x64b524529044731431882c518828c2)] ?_
  decide +kernel

theorem step302253 : Forces 13 101 13 [1,4,0,3,0,11,9,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302254 : Forces 13 101 13 [1,4,12,3,0,11,9,6,7,0,8,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step302255 : Forces 13 101 13 [1,4,0,3,12,11,9,6,7,0,8,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step302256 : Forces 13 101 13 [1,4,0,3,0,11,9,6,7,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step209963 : Forces 13 101 12 [1,4,0,3,0,11,9,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step302253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302254⟩, True.intro⟩, step302255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209964 : Forces 13 101 12 [1,4,0,3,0,0,9,6,7,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step133973 : Forces 13 101 11 [1,4,0,3,0,0,9,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step209960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209961⟩, True.intro⟩, step209962⟩, step209963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74276 : Forces 13 101 10 [1,4,0,3,0,0,9,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133973
  decide +kernel

theorem step74277 : Forces 13 101 10 [1,4,0,3,0,0,0,6,7,9,8,2] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step34787 : Forces 13 101 9 [1,4,0,3,0,0,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step74272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74273⟩, True.intro⟩, step74274⟩, step74275⟩, step74276⟩, True.intro⟩, True.intro⟩, step74277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15489 : Forces 13 101 8 [1,4,0,3,0,0,0,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step34781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34782⟩, True.intro⟩, step34783⟩, step34784⟩, step34785⟩, True.intro⟩, True.intro⟩, step34786⟩, step34787⟩, True.intro⟩
  decide +kernel

theorem step34788 : Forces 13 101 9 [1,4,0,3,0,0,0,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step34789 : Forces 13 101 9 [1,4,8,3,0,0,0,6,0,7,0,2] [] Required := by
  refine priced 40 [(3,p 0x64c5a8a94941344d18a40a51852882942),(2,p 0xc98b51529282689a2948),(3,p 0xc98b51325282279a2948),(2,p 0xc98b5132528227962948)] ?_
  decide +kernel

theorem step34790 : Forces 13 101 9 [1,4,0,3,8,0,0,6,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8c989415448314418834518828c2)] ?_
  decide +kernel

theorem step74278 : Forces 13 101 10 [1,4,0,3,0,8,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74279 : Forces 13 101 10 [1,4,9,3,0,8,0,6,0,7,0,2] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0a9473111ca40c51862883142),(555,p 0x64c5a8a94941320e61a3148),(1389,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step74280 : Forces 13 101 10 [1,4,0,3,9,8,0,6,0,7,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step133974 : Forces 13 101 11 [1,4,0,3,0,8,9,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133975 : Forces 13 101 11 [1,4,10,3,0,8,9,6,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step133976 : Forces 13 101 11 [1,4,0,3,10,8,9,6,0,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step133977 : Forces 13 101 11 [1,4,0,3,0,8,9,6,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step133978 : Forces 13 101 11 [1,4,0,3,0,8,9,6,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step74281 : Forces 13 101 10 [1,4,0,3,0,8,9,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step133974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133975⟩, True.intro⟩, step133976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133977⟩, True.intro⟩, step133978⟩, True.intro⟩
  decide +kernel

theorem step74282 : Forces 13 101 10 [1,4,0,3,0,8,0,6,9,7,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step133979 : Forces 13 101 11 [1,4,0,3,0,8,0,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133980 : Forces 13 101 11 [1,4,10,3,0,8,0,6,0,7,9,2] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step133981 : Forces 13 101 11 [1,4,0,3,10,8,0,6,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step133982 : Forces 13 101 11 [1,4,0,3,0,8,10,6,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step133983 : Forces 13 101 11 [1,4,0,3,0,8,0,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step74283 : Forces 13 101 10 [1,4,0,3,0,8,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step133979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133980⟩, True.intro⟩, step133981⟩, True.intro⟩, step133982⟩, True.intro⟩, step133983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34791 : Forces 13 101 9 [1,4,0,3,0,8,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step74278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74279⟩, True.intro⟩, step74280⟩, True.intro⟩, step74281⟩, True.intro⟩, step74282⟩, True.intro⟩, step74283⟩, True.intro⟩
  decide +kernel

theorem step74284 : Forces 13 101 10 [1,4,0,3,0,0,8,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74285 : Forces 13 101 10 [1,4,9,3,0,0,8,6,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step74286 : Forces 13 101 10 [1,4,0,3,9,0,8,6,0,7,0,2] [] Required := by
  refine priced 84 [(3,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a0524e4c831441882c518828c2),(3,p 0x3262d464a4a0524e44831441882c518828c2),(2,p 0x3262d464a4a0524e44731439882c518828c2)] ?_
  decide +kernel

theorem step133984 : Forces 13 101 11 [1,4,0,3,0,9,8,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133985 : Forces 13 101 11 [1,4,10,3,0,9,8,6,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step133986 : Forces 13 101 11 [1,4,0,3,10,9,8,6,0,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step133987 : Forces 13 101 11 [1,4,0,3,0,9,8,6,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step133988 : Forces 13 101 11 [1,4,0,3,0,9,8,6,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step74287 : Forces 13 101 10 [1,4,0,3,0,9,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step133984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133985⟩, True.intro⟩, step133986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133987⟩, True.intro⟩, step133988⟩, True.intro⟩
  decide +kernel

theorem step74288 : Forces 13 101 10 [1,4,0,3,0,0,8,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step133989 : Forces 13 101 11 [1,4,0,3,0,0,8,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step133990 : Forces 13 101 11 [1,4,10,3,0,0,8,6,0,7,9,2] [] Required := by
  refine collision 0 4 9 12 18 ?_
  decide +kernel

theorem step302257 : Forces 13 101 13 [1,4,0,3,10,0,8,6,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302258 : Forces 13 101 13 [1,4,12,3,10,0,8,6,0,7,9,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step438441 : Forces 13 101 16 [1,4,0,3,10,12,8,6,0,7,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438442 : Forces 13 101 16 [1,4,15,3,10,12,8,6,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step438443 : Forces 13 101 16 [1,4,0,3,10,12,8,6,15,7,9,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step417956 : Forces 13 101 15 [1,4,0,3,10,12,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step438441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376548 : Forces 13 101 14 [1,4,0,3,10,12,8,6,0,7,9,2] [] Required := by
  refine advance 6 8 ?_ step417956
  decide +kernel

theorem step302259 : Forces 13 101 13 [1,4,0,3,10,12,8,6,0,7,9,2] [] Required := by
  refine advance 3 5 ?_ step376548
  decide +kernel

theorem step302260 : Forces 13 101 13 [1,4,0,3,10,0,8,6,12,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step209965 : Forces 13 101 12 [1,4,0,3,10,0,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step302257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302258⟩, True.intro⟩, True.intro⟩, step302259⟩, True.intro⟩, True.intro⟩, step302260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133991 : Forces 13 101 11 [1,4,0,3,10,0,8,6,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step209965
  decide +kernel

theorem step133992 : Forces 13 101 11 [1,4,0,3,0,10,8,6,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step133993 : Forces 13 101 11 [1,4,0,3,0,0,8,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step74289 : Forces 13 101 10 [1,4,0,3,0,0,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step133989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133990⟩, True.intro⟩, step133991⟩, step133992⟩, True.intro⟩, True.intro⟩, step133993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34792 : Forces 13 101 9 [1,4,0,3,0,0,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step74284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74285⟩, True.intro⟩, step74286⟩, step74287⟩, True.intro⟩, True.intro⟩, step74288⟩, True.intro⟩, step74289⟩, True.intro⟩
  decide +kernel

theorem step34793 : Forces 13 101 9 [1,4,0,3,0,0,0,6,8,7,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step74290 : Forces 13 101 10 [1,4,0,3,0,0,0,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step74291 : Forces 13 101 10 [1,4,9,3,0,0,0,6,0,7,8,2] [] Required := by
  refine collision 0 4 9 12 17 ?_
  decide +kernel

theorem step209966 : Forces 13 101 12 [1,4,0,3,9,0,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step209967 : Forces 13 101 12 [1,4,11,3,9,0,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step376549 : Forces 13 101 14 [1,4,0,3,9,11,0,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step376550 : Forces 13 101 14 [1,4,13,3,9,11,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step417957 : Forces 13 101 15 [1,4,0,3,9,11,13,6,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417958 : Forces 13 101 15 [1,4,14,3,9,11,13,6,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step417959 : Forces 13 101 15 [1,4,0,3,9,11,13,6,14,7,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step376551 : Forces 13 101 14 [1,4,0,3,9,11,13,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step417957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376552 : Forces 13 101 14 [1,4,0,3,9,11,0,6,13,7,8,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step302261 : Forces 13 101 13 [1,4,0,3,9,11,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step376549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376551⟩, True.intro⟩, step376552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209968 : Forces 13 101 12 [1,4,0,3,9,11,0,6,0,7,8,2] [] Required := by
  refine advance 3 5 ?_ step302261
  decide +kernel

theorem step209969 : Forces 13 101 12 [1,4,0,3,9,0,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step209970 : Forces 13 101 12 [1,4,0,3,9,0,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step133994 : Forces 13 101 11 [1,4,0,3,9,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step209966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209967⟩, True.intro⟩, True.intro⟩, step209968⟩, step209969⟩, True.intro⟩, step209970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74292 : Forces 13 101 10 [1,4,0,3,9,0,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step133994
  decide +kernel

theorem step209971 : Forces 13 101 12 [1,4,0,3,0,9,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209972 : Forces 13 101 12 [1,4,11,3,0,9,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step302262 : Forces 13 101 13 [1,4,0,3,11,9,0,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step302263 : Forces 13 101 13 [1,4,12,3,11,9,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step376553 : Forces 13 101 14 [1,4,0,3,11,9,12,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376554 : Forces 13 101 14 [1,4,13,3,11,9,12,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376555 : Forces 13 101 14 [1,4,0,3,11,9,12,6,13,7,8,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step302264 : Forces 13 101 13 [1,4,0,3,11,9,12,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step376553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376556 : Forces 13 101 14 [1,4,0,3,11,9,0,6,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step376557 : Forces 13 101 14 [1,4,13,3,11,9,0,6,12,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376558 : Forces 13 101 14 [1,4,0,3,11,9,13,6,12,7,8,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step302265 : Forces 13 101 13 [1,4,0,3,11,9,0,6,12,7,8,2] [] Required := by
  refine splitGap ?_ step376556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376558⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209973 : Forces 13 101 12 [1,4,0,3,11,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step302262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302264⟩, True.intro⟩, step302265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209974 : Forces 13 101 12 [1,4,0,3,0,9,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step209975 : Forces 13 101 12 [1,4,0,3,0,9,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step133995 : Forces 13 101 11 [1,4,0,3,0,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step209971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209972⟩, True.intro⟩, step209973⟩, True.intro⟩, step209974⟩, True.intro⟩, step209975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74293 : Forces 13 101 10 [1,4,0,3,0,9,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step133995
  decide +kernel

theorem step74294 : Forces 13 101 10 [1,4,0,3,0,0,9,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step74295 : Forces 13 101 10 [1,4,0,3,0,0,0,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step34794 : Forces 13 101 9 [1,4,0,3,0,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step74290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74291⟩, True.intro⟩, step74292⟩, step74293⟩, step74294⟩, True.intro⟩, step74295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15490 : Forces 13 101 8 [1,4,0,3,0,0,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step34788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34789⟩, True.intro⟩, step34790⟩, step34791⟩, step34792⟩, True.intro⟩, step34793⟩, True.intro⟩, step34794⟩, True.intro⟩
  decide +kernel

end Pure13L101
