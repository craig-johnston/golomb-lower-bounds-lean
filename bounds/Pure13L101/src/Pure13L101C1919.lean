import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46291 : Forces 13 101 9 [3,1,0,7,0,5,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step46292 : Forces 13 101 9 [3,1,8,7,0,5,0,6,0,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0x65964c4a0a92731118a40c51862882942),(171,p 0x65964c4a0992731118a40c51862882942),(251,p 0x65964a4a0990730f14a40a51852882942),(164,p 0x32cb24a504c839878a520528c2944),(178,p 0xcb2a92941320e61e2948),(105,p 0xcb2a92941120e61a2948),(171,p 0x32caa4a50448398314a),(181,p 0x32caa4a50447398314a),(101,p 0x32ca64a50447398314a),(4,p 0xcb24a52447398314a),(177,p 0xcae4a52447398314a),(321,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step46293 : Forces 13 101 9 [3,1,0,7,8,5,0,6,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step94967 : Forces 13 101 10 [3,1,0,7,0,5,8,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step94968 : Forces 13 101 10 [3,1,9,7,0,5,8,6,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step94969 : Forces 13 101 10 [3,1,0,7,9,5,8,6,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step94970 : Forces 13 101 10 [3,1,0,7,0,5,8,6,9,0,0,2] [] Required := by
  refine priced 9996 [(103,p 0x32c98a48c520628e31462a494844818838c2),(35,p 0x32c98a48c520628e2d4626494844818838c2),(103,p 0x32c98a48c520628e2d4626494834618830c2),(1069,p 0x65931491e314824418820c2)] ?_
  decide +kernel

theorem step159322 : Forces 13 101 11 [3,1,0,7,0,5,8,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159323 : Forces 13 101 11 [3,1,10,7,0,5,8,6,0,9,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step159324 : Forces 13 101 11 [3,1,0,7,10,5,8,6,0,9,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98940949c4a4c2c518828c2),(834,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step159325 : Forces 13 101 11 [3,1,0,7,0,5,8,6,10,9,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step159326 : Forces 13 101 11 [3,1,0,7,0,5,8,6,0,9,10,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step94971 : Forces 13 101 10 [3,1,0,7,0,5,8,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step159322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159323⟩, True.intro⟩, step159324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159325⟩, True.intro⟩, step159326⟩, True.intro⟩
  decide +kernel

theorem step159327 : Forces 13 101 11 [3,1,0,7,0,5,8,6,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step159328 : Forces 13 101 11 [3,1,10,7,0,5,8,6,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159329 : Forces 13 101 11 [3,1,0,7,10,5,8,6,0,0,9,2] [] Required := by
  refine priced 10002 [(385,p 0x32c98940b49c4a4c34618828c2),(769,p 0x195ca4a04a4e24418820c2),(384,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step159330 : Forces 13 101 11 [3,1,0,7,0,5,8,6,10,0,9,2] [] Required := by
  refine priced 9999 [(741,p 0x326292294822394824418820c2),(370,p 0x326292294822314824418820c2),(370,p 0x192d491e314824418820c2),(371,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159331 : Forces 13 101 11 [3,1,0,7,0,5,8,6,0,10,9,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step94972 : Forces 13 101 10 [3,1,0,7,0,5,8,6,0,0,9,2] [] Required := by
  refine splitGap ?_ step159327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159328⟩, True.intro⟩, step159329⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159330⟩, step159331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46294 : Forces 13 101 9 [3,1,0,7,0,5,8,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step94967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94968⟩, True.intro⟩, step94969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94970⟩, step94971⟩, step94972⟩, True.intro⟩
  decide +kernel

theorem step94973 : Forces 13 101 10 [3,1,0,7,0,5,0,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94974 : Forces 13 101 10 [3,1,9,7,0,5,0,6,8,0,0,2] [] Required := by
  refine priced 10002 [(149,p 0x32c98a48c520a9273131ca40c51862883142),(148,p 0x32c98a48c520a92731118a40c51862882942),(941,p 0x659294914a41320e61a2948),(198,p 0xcb25292448398314a),(1534,p 0xc94a50739c314a)] ?_
  decide +kernel

theorem step94975 : Forces 13 101 10 [3,1,0,7,9,5,0,6,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step94976 : Forces 13 101 10 [3,1,0,7,0,5,9,6,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step94977 : Forces 13 101 10 [3,1,0,7,0,5,0,6,8,9,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step159332 : Forces 13 101 11 [3,1,0,7,0,5,0,6,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159333 : Forces 13 101 11 [3,1,10,7,0,5,0,6,8,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159334 : Forces 13 101 11 [3,1,0,7,10,5,0,6,8,0,9,2] [] Required := by
  refine priced 9999 [(556,p 0xc98a48c520a92730939441c834618830c2),(277,p 0xc98a48c520992730839439c834618830c2),(834,p 0xa52839ce),(1111,p 0x5294)] ?_
  decide +kernel

theorem step159335 : Forces 13 101 11 [3,1,0,7,0,5,10,6,8,0,9,2] [] Required := by
  refine priced 10004 [(263,p 0xc98a48c520628e294626414834618830c2),(176,p 0x64c5246290294722394824418820c2),(965,p 0x32529229481e314824418820c2)] ?_
  decide +kernel

theorem step159336 : Forces 13 101 11 [3,1,0,7,0,5,0,6,8,10,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834618828c2),(1,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step94978 : Forces 13 101 10 [3,1,0,7,0,5,0,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step159332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159333⟩, True.intro⟩, step159334⟩, True.intro⟩, step159335⟩, True.intro⟩, True.intro⟩, step159336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46295 : Forces 13 101 9 [3,1,0,7,0,5,0,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step94973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94974⟩, True.intro⟩, step94975⟩, True.intro⟩, step94976⟩, True.intro⟩, True.intro⟩, step94977⟩, step94978⟩, True.intro⟩
  decide +kernel

theorem step94979 : Forces 13 101 10 [3,1,0,7,0,5,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94980 : Forces 13 101 10 [3,1,9,7,0,5,0,6,0,8,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step94981 : Forces 13 101 10 [3,1,0,7,9,5,0,6,0,8,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step159337 : Forces 13 101 11 [3,1,0,7,0,5,9,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159338 : Forces 13 101 11 [3,1,10,7,0,5,9,6,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step159339 : Forces 13 101 11 [3,1,0,7,10,5,9,6,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step159340 : Forces 13 101 11 [3,1,0,7,0,5,9,6,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step159341 : Forces 13 101 11 [3,1,0,7,0,5,9,6,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step94982 : Forces 13 101 10 [3,1,0,7,0,5,9,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step159337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159338⟩, True.intro⟩, step159339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159340⟩, True.intro⟩, step159341⟩, True.intro⟩
  decide +kernel

theorem step94983 : Forces 13 101 10 [3,1,0,7,0,5,0,6,9,8,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step159342 : Forces 13 101 11 [3,1,0,7,0,5,0,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159343 : Forces 13 101 11 [3,1,10,7,0,5,0,6,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159344 : Forces 13 101 11 [3,1,0,7,10,5,0,6,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step339196 : Forces 13 101 13 [3,1,0,7,0,5,10,6,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339197 : Forces 13 101 13 [3,1,12,7,0,5,10,6,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step339198 : Forces 13 101 13 [3,1,0,7,12,5,10,6,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step339199 : Forces 13 101 13 [3,1,0,7,0,5,10,6,12,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step243298 : Forces 13 101 12 [3,1,0,7,0,5,10,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step339196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339197⟩, True.intro⟩, step339198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159345 : Forces 13 101 11 [3,1,0,7,0,5,10,6,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step243298
  decide +kernel

theorem step159346 : Forces 13 101 11 [3,1,0,7,0,5,0,6,10,8,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834618828c2),(1,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step94984 : Forces 13 101 10 [3,1,0,7,0,5,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step159342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159343⟩, True.intro⟩, step159344⟩, True.intro⟩, step159345⟩, True.intro⟩, step159346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46296 : Forces 13 101 9 [3,1,0,7,0,5,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step94979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94980⟩, True.intro⟩, step94981⟩, True.intro⟩, step94982⟩, True.intro⟩, step94983⟩, True.intro⟩, step94984⟩, True.intro⟩
  decide +kernel

theorem step94985 : Forces 13 101 10 [3,1,0,7,0,5,0,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94986 : Forces 13 101 10 [3,1,9,7,0,5,0,6,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94987 : Forces 13 101 10 [3,1,0,7,9,5,0,6,0,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step243299 : Forces 13 101 12 [3,1,0,7,0,5,9,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step243300 : Forces 13 101 12 [3,1,11,7,0,5,9,6,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step243301 : Forces 13 101 12 [3,1,0,7,11,5,9,6,0,0,8,2] [] Required := by
  refine priced 9997 [(278,p 0x659312816938a4984a4a34618830c2),(555,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step339200 : Forces 13 101 13 [3,1,0,7,0,5,9,6,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339201 : Forces 13 101 13 [3,1,12,7,0,5,9,6,11,0,8,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step339202 : Forces 13 101 13 [3,1,0,7,12,5,9,6,11,0,8,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step339203 : Forces 13 101 13 [3,1,0,7,0,5,9,6,11,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step243302 : Forces 13 101 12 [3,1,0,7,0,5,9,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step339200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339201⟩, True.intro⟩, step339202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339204 : Forces 13 101 13 [3,1,0,7,0,5,9,6,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step339205 : Forces 13 101 13 [3,1,12,7,0,5,9,6,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step339206 : Forces 13 101 13 [3,1,0,7,12,5,9,6,0,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step339207 : Forces 13 101 13 [3,1,0,7,0,5,9,6,12,11,8,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step243303 : Forces 13 101 12 [3,1,0,7,0,5,9,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step339204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339205⟩, True.intro⟩, step339206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159347 : Forces 13 101 11 [3,1,0,7,0,5,9,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step243299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243300⟩, True.intro⟩, step243301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step243302⟩, step243303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94988 : Forces 13 101 10 [3,1,0,7,0,5,9,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159347
  decide +kernel

theorem step243304 : Forces 13 101 12 [3,1,0,7,0,5,0,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243305 : Forces 13 101 12 [3,1,11,7,0,5,0,6,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step243306 : Forces 13 101 12 [3,1,0,7,11,5,0,6,9,0,8,2] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step339208 : Forces 13 101 13 [3,1,0,7,0,5,11,6,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339209 : Forces 13 101 13 [3,1,12,7,0,5,11,6,9,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step339210 : Forces 13 101 13 [3,1,0,7,12,5,11,6,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step339211 : Forces 13 101 13 [3,1,0,7,0,5,11,6,9,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step243307 : Forces 13 101 12 [3,1,0,7,0,5,11,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step339208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339209⟩, True.intro⟩, step339210⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339212 : Forces 13 101 13 [3,1,0,7,0,5,0,6,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step339213 : Forces 13 101 13 [3,1,12,7,0,5,0,6,9,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step339214 : Forces 13 101 13 [3,1,0,7,12,5,0,6,9,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step339215 : Forces 13 101 13 [3,1,0,7,0,5,12,6,9,11,8,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step243308 : Forces 13 101 12 [3,1,0,7,0,5,0,6,9,11,8,2] [] Required := by
  refine splitGap ?_ step339212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339213⟩, True.intro⟩, step339214⟩, True.intro⟩, step339215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159348 : Forces 13 101 11 [3,1,0,7,0,5,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step243304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243305⟩, True.intro⟩, step243306⟩, True.intro⟩, step243307⟩, True.intro⟩, True.intro⟩, step243308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94989 : Forces 13 101 10 [3,1,0,7,0,5,0,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159348
  decide +kernel

theorem step243309 : Forces 13 101 12 [3,1,0,7,0,5,0,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243310 : Forces 13 101 12 [3,1,11,7,0,5,0,6,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step339216 : Forces 13 101 13 [3,1,0,7,11,5,0,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step339217 : Forces 13 101 13 [3,1,12,7,11,5,0,6,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step339218 : Forces 13 101 13 [3,1,0,7,11,5,12,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step339219 : Forces 13 101 13 [3,1,0,7,11,5,0,6,12,9,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step243311 : Forces 13 101 12 [3,1,0,7,11,5,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step339216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339218⟩, True.intro⟩, step339219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243312 : Forces 13 101 12 [3,1,0,7,0,5,11,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step243313 : Forces 13 101 12 [3,1,0,7,0,5,0,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159349 : Forces 13 101 11 [3,1,0,7,0,5,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step243309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243310⟩, True.intro⟩, step243311⟩, True.intro⟩, step243312⟩, True.intro⟩, step243313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94990 : Forces 13 101 10 [3,1,0,7,0,5,0,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step159349
  decide +kernel

theorem step46297 : Forces 13 101 9 [3,1,0,7,0,5,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step94985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94986⟩, True.intro⟩, step94987⟩, True.intro⟩, step94988⟩, True.intro⟩, step94989⟩, step94990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20317 : Forces 13 101 8 [3,1,0,7,0,5,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step46291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46292⟩, True.intro⟩, step46293⟩, True.intro⟩, step46294⟩, True.intro⟩, step46295⟩, step46296⟩, step46297⟩, True.intro⟩
  decide +kernel

theorem step46298 : Forces 13 101 9 [3,1,0,0,7,5,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step46299 : Forces 13 101 9 [3,1,8,0,7,5,0,6,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step46300 : Forces 13 101 9 [3,1,0,8,7,5,0,6,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step46301 : Forces 13 101 9 [3,1,0,0,7,5,8,6,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step94991 : Forces 13 101 10 [3,1,0,0,7,5,0,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step94992 : Forces 13 101 10 [3,1,9,0,7,5,0,6,8,0,0,2] [] Required := by
  refine priced 9998 [(735,p 0x32c98a48c520a92730839478c41862083102),(294,p 0x3252944473982108),(147,p 0xc94a50739c2108),(1618,p 0x64a52839ce)] ?_
  decide +kernel

theorem step94993 : Forces 13 101 10 [3,1,0,9,7,5,0,6,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step94994 : Forces 13 101 10 [3,1,0,0,7,5,9,6,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step94995 : Forces 13 101 10 [3,1,0,0,7,5,0,6,8,9,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step159350 : Forces 13 101 11 [3,1,0,0,7,5,0,6,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step159351 : Forces 13 101 11 [3,1,10,0,7,5,0,6,8,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159352 : Forces 13 101 11 [3,1,0,10,7,5,0,6,8,0,9,2] [] Required := by
  refine priced 9999 [(556,p 0xc98a48c520a92730939441c834618830c2),(277,p 0xc98a48c520992730839439c834618830c2),(834,p 0xa52839ce),(1111,p 0x5294)] ?_
  decide +kernel

theorem step159353 : Forces 13 101 11 [3,1,0,0,7,5,10,6,8,0,9,2] [] Required := by
  refine priced 9999 [(741,p 0x19314914a40f24418820c2),(370,p 0x19314914a40d24418820c2),(370,p 0xc96a48d24418820c2),(371,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step159354 : Forces 13 101 11 [3,1,0,0,7,5,0,6,8,10,9,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step94996 : Forces 13 101 10 [3,1,0,0,7,5,0,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step159350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159351⟩, step159352⟩, True.intro⟩, True.intro⟩, step159353⟩, True.intro⟩, True.intro⟩, step159354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46302 : Forces 13 101 9 [3,1,0,0,7,5,0,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step94991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94992⟩, step94993⟩, True.intro⟩, True.intro⟩, step94994⟩, True.intro⟩, True.intro⟩, step94995⟩, step94996⟩, True.intro⟩
  decide +kernel

theorem step94997 : Forces 13 101 10 [3,1,0,0,7,5,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step94998 : Forces 13 101 10 [3,1,9,0,7,5,0,6,0,8,0,2] [] Required := by
  refine priced 9998 [(735,p 0x3262d464c4a0a92730839478c41862083102),(294,p 0xc5ac4a524473982108),(147,p 0x316b12948739c2108),(1471,p 0x18b5894a439ce),(147,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step94999 : Forces 13 101 10 [3,1,0,9,7,5,0,6,0,8,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step95000 : Forces 13 101 10 [3,1,0,0,7,5,9,6,0,8,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95001 : Forces 13 101 10 [3,1,0,0,7,5,0,6,9,8,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step159355 : Forces 13 101 11 [3,1,0,0,7,5,0,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step159356 : Forces 13 101 11 [3,1,10,0,7,5,0,6,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159357 : Forces 13 101 11 [3,1,0,10,7,5,0,6,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step159358 : Forces 13 101 11 [3,1,0,0,7,5,10,6,0,8,9,2] [] Required := by
  refine priced 10003 [(417,p 0x64c4a0524e252612929134618830c2),(833,p 0xa92940d1c318818c2),(833,p 0x992940b1c318818c2),(834,p 0x4a52)] ?_
  decide +kernel

theorem step398601 : Forces 13 101 14 [3,1,0,0,7,5,0,6,10,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step398602 : Forces 13 101 14 [3,1,13,0,7,5,0,6,10,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step398603 : Forces 13 101 14 [3,1,0,13,7,5,0,6,10,8,9,2] [] Required := by
  refine priced 12 [(1,p 0xa94730939439c834618830c2)] ?_
  decide +kernel

theorem step398604 : Forces 13 101 14 [3,1,0,0,7,5,13,6,10,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step339220 : Forces 13 101 13 [3,1,0,0,7,5,0,6,10,8,9,2] [] Required := by
  refine splitGap ?_ step398601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398602⟩, step398603⟩, True.intro⟩, True.intro⟩, step398604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243314 : Forces 13 101 12 [3,1,0,0,7,5,0,6,10,8,9,2] [] Required := by
  refine advance 4 6 ?_ step339220
  decide +kernel

theorem step159359 : Forces 13 101 11 [3,1,0,0,7,5,0,6,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step243314
  decide +kernel

theorem step95002 : Forces 13 101 10 [3,1,0,0,7,5,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step159355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159356⟩, step159357⟩, True.intro⟩, True.intro⟩, step159358⟩, True.intro⟩, step159359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46303 : Forces 13 101 9 [3,1,0,0,7,5,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step94997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94998⟩, step94999⟩, True.intro⟩, True.intro⟩, step95000⟩, True.intro⟩, step95001⟩, True.intro⟩, step95002⟩, True.intro⟩
  decide +kernel

theorem step95003 : Forces 13 101 10 [3,1,0,0,7,5,0,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step95004 : Forces 13 101 10 [3,1,9,0,7,5,0,6,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95005 : Forces 13 101 10 [3,1,0,9,7,5,0,6,0,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step95006 : Forces 13 101 10 [3,1,0,0,7,5,9,6,0,0,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x655252812938d1c318818c2),(1666,p 0x2e992940d1c318818c2)] ?_
  decide +kernel

theorem step243315 : Forces 13 101 12 [3,1,0,0,7,5,0,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step243316 : Forces 13 101 12 [3,1,11,0,7,5,0,6,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step243317 : Forces 13 101 12 [3,1,0,11,7,5,0,6,9,0,8,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939439c834618828c2)] ?_
  decide +kernel

theorem step243318 : Forces 13 101 12 [3,1,0,0,7,5,11,6,9,0,8,2] [] Required := by
  refine priced 9999 [(476,p 0x64c52462902d4714a31134618830c2),(476,p 0x19314916a40d24418820c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step398605 : Forces 13 101 14 [3,1,0,0,7,5,0,6,9,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step448994 : Forces 13 101 17 [3,1,13,0,7,5,0,6,9,11,8,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step448995 : Forces 13 101 17 [3,1,13,16,7,5,0,6,9,11,8,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step448996 : Forces 13 101 17 [3,1,13,0,7,5,16,6,9,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step443587 : Forces 13 101 16 [3,1,13,0,7,5,0,6,9,11,8,2] [] Required := by
  refine splitGap ?_ step448994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448995⟩, True.intro⟩, True.intro⟩, step448996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430098 : Forces 13 101 15 [3,1,13,0,7,5,0,6,9,11,8,2] [] Required := by
  refine advance 7 9 ?_ step443587
  decide +kernel

theorem step398606 : Forces 13 101 14 [3,1,13,0,7,5,0,6,9,11,8,2] [] Required := by
  refine advance 1 3 ?_ step430098
  decide +kernel

theorem step398607 : Forces 13 101 14 [3,1,0,13,7,5,0,6,9,11,8,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step398608 : Forces 13 101 14 [3,1,0,0,7,5,13,6,9,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step339221 : Forces 13 101 13 [3,1,0,0,7,5,0,6,9,11,8,2] [] Required := by
  refine splitGap ?_ step398605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398606⟩, step398607⟩, True.intro⟩, True.intro⟩, step398608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243319 : Forces 13 101 12 [3,1,0,0,7,5,0,6,9,11,8,2] [] Required := by
  refine advance 4 6 ?_ step339221
  decide +kernel

theorem step159360 : Forces 13 101 11 [3,1,0,0,7,5,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step243315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243316⟩, step243317⟩, True.intro⟩, True.intro⟩, step243318⟩, True.intro⟩, True.intro⟩, step243319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95007 : Forces 13 101 10 [3,1,0,0,7,5,0,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159360
  decide +kernel

theorem step243320 : Forces 13 101 12 [3,1,0,0,7,5,0,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step243321 : Forces 13 101 12 [3,1,11,0,7,5,0,6,0,9,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step243322 : Forces 13 101 12 [3,1,0,11,7,5,0,6,0,9,8,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step243323 : Forces 13 101 12 [3,1,0,0,7,5,11,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step243324 : Forces 13 101 12 [3,1,0,0,7,5,0,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step159361 : Forces 13 101 11 [3,1,0,0,7,5,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step243320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243321⟩, step243322⟩, True.intro⟩, True.intro⟩, step243323⟩, True.intro⟩, step243324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95008 : Forces 13 101 10 [3,1,0,0,7,5,0,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step159361
  decide +kernel

theorem step46304 : Forces 13 101 9 [3,1,0,0,7,5,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step95003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95004⟩, step95005⟩, True.intro⟩, True.intro⟩, step95006⟩, True.intro⟩, step95007⟩, step95008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20318 : Forces 13 101 8 [3,1,0,0,7,5,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step46298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46299⟩, step46300⟩, True.intro⟩, True.intro⟩, step46301⟩, True.intro⟩, step46302⟩, step46303⟩, step46304⟩, True.intro⟩
  decide +kernel

end Pure13L101
