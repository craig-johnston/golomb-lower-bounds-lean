import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16575 : Forces 13 101 8 [1,5,0,4,0,3,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step16576 : Forces 13 101 8 [1,5,7,4,0,3,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(267,p 0xcb2cb2a9473111ca40c51862883142),(133,p 0x32cb2aa649cc3c62903146),(133,p 0x1965955320e61e3148),(134,p 0x196594d320e61e3148),(133,p 0x196574d320e61e3148),(133,p 0x196554d120e61a2948),(1067,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step16577 : Forces 13 101 8 [1,5,0,4,7,3,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(455,p 0xcb2cb2a92730839441c834618830c2),(454,p 0xcb2caa990730739439c834518828c2),(1818,p 0xcaa9a239ce)] ?_
  decide +kernel

theorem step36980 : Forces 13 101 9 [1,5,0,4,0,3,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step36981 : Forces 13 101 9 [1,5,8,4,0,3,7,0,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0x659655290712831120a40e51872883942),(530,p 0xcb2ca64a0e25061e3148),(455,p 0xcb2ca64a0e21061e3148),(530,p 0xcb2aa64a0e21061e3148),(379,p 0x6594d321071a2948)] ?_
  decide +kernel

theorem step36982 : Forces 13 101 9 [1,5,0,4,8,3,7,0,0,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x659659290714830a41442083c718838c2),(476,p 0xcb2aa6420e1c318818c2),(477,p 0x32ca642101c318818c2),(952,p 0x32aa64210)] ?_
  decide +kernel

theorem step36983 : Forces 13 101 9 [1,5,0,4,0,3,7,8,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x6595ca4a04a4e252622394824418820c2),(417,p 0x65954a4a04a4e25261e314824418820c2),(417,p 0x32caa4a5025271e314824418820c2),(1250,p 0x325294)] ?_
  decide +kernel

theorem step36984 : Forces 13 101 9 [1,5,0,4,0,3,7,0,8,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step78015 : Forces 13 101 10 [1,5,0,4,0,3,7,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step78016 : Forces 13 101 10 [1,5,9,4,0,3,7,0,0,8,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d4655290712831120a40e51872883942),(690,p 0x64c5a8ca64a0e21061e3148),(1207,p 0x64c5a8aa6420e21061a2948)] ?_
  decide +kernel

theorem step78017 : Forces 13 101 10 [1,5,0,4,9,3,7,0,0,8,0,2] [] Required := by
  refine priced 10006 [(227,p 0x3262d4659290714830941442083c718838c2),(228,p 0x3262d4659290714830941442083c618830c2),(909,p 0xc98b5154c841c420c24318818c2),(1363,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step78018 : Forces 13 101 10 [1,5,0,4,0,3,7,9,0,8,0,2] [] Required := by
  refine priced 10002 [(667,p 0x3262d464a4a04a4e252622394824418820c2),(333,p 0x3262d464a4a04a4e25261e394824418820c2),(667,p 0xc98b51525281e314824418820c2),(1333,p 0x5ad6)] ?_
  decide +kernel

theorem step78019 : Forces 13 101 10 [1,5,0,4,0,3,7,0,9,8,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a4a0e25061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step308218 : Forces 13 101 13 [1,5,0,4,0,3,7,0,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step308219 : Forces 13 101 13 [1,5,12,4,0,3,7,0,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step308220 : Forces 13 101 13 [1,5,0,4,12,3,7,0,0,8,9,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step308221 : Forces 13 101 13 [1,5,0,4,0,3,7,12,0,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step308222 : Forces 13 101 13 [1,5,0,4,0,3,7,0,12,8,9,2] [] Required := by
  refine priced 10002 [(1111,p 0x2a4a0e25061e394824418820c2),(556,p 0x26420e21061e394824418820c2)] ?_
  decide +kernel

theorem step215441 : Forces 13 101 12 [1,5,0,4,0,3,7,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step308218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308219⟩, True.intro⟩, step308220⟩, True.intro⟩, True.intro⟩, step308221⟩, step308222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138334 : Forces 13 101 11 [1,5,0,4,0,3,7,0,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step215441
  decide +kernel

theorem step78020 : Forces 13 101 10 [1,5,0,4,0,3,7,0,0,8,9,2] [] Required := by
  refine advance 5 7 ?_ step138334
  decide +kernel

theorem step36985 : Forces 13 101 9 [1,5,0,4,0,3,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step78015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78016⟩, True.intro⟩, step78017⟩, True.intro⟩, True.intro⟩, step78018⟩, step78019⟩, True.intro⟩, step78020⟩, True.intro⟩
  decide +kernel

theorem step36986 : Forces 13 101 9 [1,5,0,4,0,3,7,0,0,0,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step16578 : Forces 13 101 8 [1,5,0,4,0,3,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step36980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36981⟩, True.intro⟩, step36982⟩, True.intro⟩, True.intro⟩, step36983⟩, step36984⟩, step36985⟩, step36986⟩, True.intro⟩
  decide +kernel

theorem step36987 : Forces 13 101 9 [1,5,0,4,0,3,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step36988 : Forces 13 101 9 [1,5,8,4,0,3,0,7,0,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0992730f18a40c51862883142),(556,p 0xcb2a94941120e61a3148),(741,p 0xcb2a92941120e61a2948),(740,p 0x32aa64a50447398314a),(186,p 0x32aa64a50)] ?_
  decide +kernel

theorem step36989 : Forces 13 101 9 [1,5,0,4,8,3,0,7,0,0,0,2] [] Required := by
  refine priced 10003 [(270,p 0x65964c4a0a94730939441c83c618830c2),(271,p 0x65964c4a0a94730939441c834618830c2),(270,p 0x65964a4a0992730839441c834618830c2),(2027,p 0x325294)] ?_
  decide +kernel

theorem step78021 : Forces 13 101 10 [1,5,0,4,0,3,8,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step78022 : Forces 13 101 10 [1,5,9,4,0,3,8,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step78023 : Forces 13 101 10 [1,5,0,4,9,3,8,7,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step78024 : Forces 13 101 10 [1,5,0,4,0,3,8,7,9,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0x6592d491e314824418820c2),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step138335 : Forces 13 101 11 [1,5,0,4,0,3,8,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step138336 : Forces 13 101 11 [1,5,10,4,0,3,8,7,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step138337 : Forces 13 101 11 [1,5,0,4,10,3,8,7,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step138338 : Forces 13 101 11 [1,5,0,4,0,3,8,7,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step380540 : Forces 13 101 14 [1,5,0,4,0,3,8,7,0,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step380541 : Forces 13 101 14 [1,5,13,4,0,3,8,7,0,9,10,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step380542 : Forces 13 101 14 [1,5,0,4,13,3,8,7,0,9,10,2] [] Required := by
  refine priced 6 [(1,p 0xa94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step380543 : Forces 13 101 14 [1,5,0,4,0,3,8,7,13,9,10,2] [] Required := by
  refine priced 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step308223 : Forces 13 101 13 [1,5,0,4,0,3,8,7,0,9,10,2] [] Required := by
  refine splitGap ?_ step380540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380541⟩, True.intro⟩, step380542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215442 : Forces 13 101 12 [1,5,0,4,0,3,8,7,0,9,10,2] [] Required := by
  refine advance 10 12 ?_ step308223
  decide +kernel

theorem step138339 : Forces 13 101 11 [1,5,0,4,0,3,8,7,0,9,10,2] [] Required := by
  refine advance 5 7 ?_ step215442
  decide +kernel

theorem step78025 : Forces 13 101 10 [1,5,0,4,0,3,8,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step138335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138336⟩, True.intro⟩, step138337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138338⟩, True.intro⟩, step138339⟩, True.intro⟩
  decide +kernel

theorem step78026 : Forces 13 101 10 [1,5,0,4,0,3,8,7,0,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step36990 : Forces 13 101 9 [1,5,0,4,0,3,8,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step78021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78022⟩, True.intro⟩, step78023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78024⟩, step78025⟩, step78026⟩, True.intro⟩
  decide +kernel

theorem step78027 : Forces 13 101 10 [1,5,0,4,0,3,0,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78028 : Forces 13 101 10 [1,5,9,4,0,3,0,7,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step78029 : Forces 13 101 10 [1,5,0,4,9,3,0,7,8,0,0,2] [] Required := by
  refine priced 9997 [(500,p 0x32c98a48c520a94730939449c834618830c2),(333,p 0x32c98a48c520992730839439c834618830c2),(1500,p 0x325294)] ?_
  decide +kernel

theorem step78030 : Forces 13 101 10 [1,5,0,4,0,3,9,7,8,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0x6592d491e314824418820c2),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step78031 : Forces 13 101 10 [1,5,0,4,0,3,0,7,8,9,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138340 : Forces 13 101 11 [1,5,0,4,0,3,0,7,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138341 : Forces 13 101 11 [1,5,10,4,0,3,0,7,8,0,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step138342 : Forces 13 101 11 [1,5,0,4,10,3,0,7,8,0,9,2] [] Required := by
  refine priced 9997 [(500,p 0xc98a48c520a94730939449c834618830c2),(333,p 0xc98a48c520992730839439c834618830c2),(1500,p 0x5294)] ?_
  decide +kernel

theorem step138343 : Forces 13 101 11 [1,5,0,4,0,3,10,7,8,0,9,2] [] Required := by
  refine priced 9997 [(333,p 0xc98a48c5205a8e294626414834618830c2),(667,p 0x32629229481e314824418820c2),(333,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step138344 : Forces 13 101 11 [1,5,0,4,0,3,0,7,8,10,9,2] [] Required := by
  refine priced 10004 [(385,p 0x1528e622414834618830c2),(769,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step78032 : Forces 13 101 10 [1,5,0,4,0,3,0,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step138340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138341⟩, True.intro⟩, step138342⟩, True.intro⟩, step138343⟩, True.intro⟩, True.intro⟩, step138344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36991 : Forces 13 101 9 [1,5,0,4,0,3,0,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step78027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78028⟩, True.intro⟩, step78029⟩, True.intro⟩, step78030⟩, True.intro⟩, True.intro⟩, step78031⟩, step78032⟩, True.intro⟩
  decide +kernel

theorem step78033 : Forces 13 101 10 [1,5,0,4,0,3,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78034 : Forces 13 101 10 [1,5,9,4,0,3,0,7,0,8,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step78035 : Forces 13 101 10 [1,5,0,4,9,3,0,7,0,8,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step138345 : Forces 13 101 11 [1,5,0,4,0,3,9,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step138346 : Forces 13 101 11 [1,5,10,4,0,3,9,7,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step138347 : Forces 13 101 11 [1,5,0,4,10,3,9,7,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step138348 : Forces 13 101 11 [1,5,0,4,0,3,9,7,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step138349 : Forces 13 101 11 [1,5,0,4,0,3,9,7,0,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step78036 : Forces 13 101 10 [1,5,0,4,0,3,9,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step138345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138346⟩, True.intro⟩, step138347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138348⟩, True.intro⟩, step138349⟩, True.intro⟩
  decide +kernel

theorem step78037 : Forces 13 101 10 [1,5,0,4,0,3,0,7,9,8,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138350 : Forces 13 101 11 [1,5,0,4,0,3,0,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138351 : Forces 13 101 11 [1,5,10,4,0,3,0,7,0,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step138352 : Forces 13 101 11 [1,5,0,4,10,3,0,7,0,8,9,2] [] Required := by
  refine collision 3 6 9 11 17 ?_
  decide +kernel

theorem step138353 : Forces 13 101 11 [1,5,0,4,0,3,10,7,0,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step138354 : Forces 13 101 11 [1,5,0,4,0,3,0,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step78038 : Forces 13 101 10 [1,5,0,4,0,3,0,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step138350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138351⟩, True.intro⟩, step138352⟩, True.intro⟩, step138353⟩, True.intro⟩, step138354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36992 : Forces 13 101 9 [1,5,0,4,0,3,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step78033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78034⟩, True.intro⟩, step78035⟩, True.intro⟩, step78036⟩, True.intro⟩, step78037⟩, True.intro⟩, step78038⟩, True.intro⟩
  decide +kernel

theorem step78039 : Forces 13 101 10 [1,5,0,4,0,3,0,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78040 : Forces 13 101 10 [1,5,9,4,0,3,0,7,0,0,8,2] [] Required := by
  refine priced 10001 [(213,p 0x1964c4a0992730f18a40c51862883142),(425,p 0x65525282241cc3462903146),(1277,p 0x32a92941120e61a2948),(425,p 0x32992941120e61a2948),(1915,p 0x4a52)] ?_
  decide +kernel

theorem step78041 : Forces 13 101 10 [1,5,0,4,9,3,0,7,0,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x1964c4a0a94730939441c83c618830c2),(1,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x2a4a52),(3,p 0x5294)] ?_
  decide +kernel

theorem step215443 : Forces 13 101 12 [1,5,0,4,0,3,9,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step215444 : Forces 13 101 12 [1,5,11,4,0,3,9,7,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step215445 : Forces 13 101 12 [1,5,0,4,11,3,9,7,0,0,8,2] [] Required := by
  refine priced 10002 [(741,p 0x32c94940949c4a4c34618830c2),(370,p 0x324a521c318818c2),(3704,p 0x2a4a52)] ?_
  decide +kernel

theorem step380544 : Forces 13 101 14 [1,5,0,4,0,3,9,7,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step380545 : Forces 13 101 14 [1,5,13,4,0,3,9,7,11,0,8,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step380546 : Forces 13 101 14 [1,5,0,4,13,3,9,7,11,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step380547 : Forces 13 101 14 [1,5,0,4,0,3,9,7,11,13,8,2] [] Required := by
  refine priced 9996 [(270,p 0x2649483c618830c2),(1081,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step308224 : Forces 13 101 13 [1,5,0,4,0,3,9,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step380544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380545⟩, True.intro⟩, step380546⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215446 : Forces 13 101 12 [1,5,0,4,0,3,9,7,11,0,8,2] [] Required := by
  refine advance 5 7 ?_ step308224
  decide +kernel

theorem step215447 : Forces 13 101 12 [1,5,0,4,0,3,9,7,0,11,8,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step138355 : Forces 13 101 11 [1,5,0,4,0,3,9,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step215443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215444⟩, True.intro⟩, step215445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215446⟩, step215447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78042 : Forces 13 101 10 [1,5,0,4,0,3,9,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138355
  decide +kernel

theorem step215448 : Forces 13 101 12 [1,5,0,4,0,3,0,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215449 : Forces 13 101 12 [1,5,11,4,0,3,0,7,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step215450 : Forces 13 101 12 [1,5,0,4,11,3,0,7,9,0,8,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520a94730939441c834618830c2),(769,p 0xa52818c6),(770,p 0x5294)] ?_
  decide +kernel

theorem step308225 : Forces 13 101 13 [1,5,0,4,0,3,11,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step308226 : Forces 13 101 13 [1,5,12,4,0,3,11,7,9,0,8,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step308227 : Forces 13 101 13 [1,5,0,4,12,3,11,7,9,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step308228 : Forces 13 101 13 [1,5,0,4,0,3,11,7,9,12,8,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step215451 : Forces 13 101 12 [1,5,0,4,0,3,11,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step308225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308226⟩, True.intro⟩, step308227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308229 : Forces 13 101 13 [1,5,0,4,0,3,0,7,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308230 : Forces 13 101 13 [1,5,12,4,0,3,0,7,9,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step308231 : Forces 13 101 13 [1,5,0,4,12,3,0,7,9,11,8,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step308232 : Forces 13 101 13 [1,5,0,4,0,3,12,7,9,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step215452 : Forces 13 101 12 [1,5,0,4,0,3,0,7,9,11,8,2] [] Required := by
  refine splitGap ?_ step308229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308230⟩, True.intro⟩, step308231⟩, True.intro⟩, step308232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138356 : Forces 13 101 11 [1,5,0,4,0,3,0,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step215448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215449⟩, True.intro⟩, step215450⟩, True.intro⟩, step215451⟩, True.intro⟩, True.intro⟩, step215452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78043 : Forces 13 101 10 [1,5,0,4,0,3,0,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138356
  decide +kernel

theorem step215453 : Forces 13 101 12 [1,5,0,4,0,3,0,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215454 : Forces 13 101 12 [1,5,11,4,0,3,0,7,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step215455 : Forces 13 101 12 [1,5,0,4,11,3,0,7,0,9,8,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0a94730939441c834618830c2),(435,p 0x64c4a0a92730839441c834618830c2),(218,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step308233 : Forces 13 101 13 [1,5,0,4,0,3,11,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308234 : Forces 13 101 13 [1,5,12,4,0,3,11,7,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step308235 : Forces 13 101 13 [1,5,0,4,12,3,11,7,0,9,8,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step308236 : Forces 13 101 13 [1,5,0,4,0,3,11,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step215456 : Forces 13 101 12 [1,5,0,4,0,3,11,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step308233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308234⟩, True.intro⟩, step308235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308237 : Forces 13 101 13 [1,5,0,4,0,3,0,7,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308238 : Forces 13 101 13 [1,5,12,4,0,3,0,7,11,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step308239 : Forces 13 101 13 [1,5,0,4,12,3,0,7,11,9,8,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step308240 : Forces 13 101 13 [1,5,0,4,0,3,12,7,11,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step215457 : Forces 13 101 12 [1,5,0,4,0,3,0,7,11,9,8,2] [] Required := by
  refine splitGap ?_ step308237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308238⟩, True.intro⟩, step308239⟩, True.intro⟩, step308240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138357 : Forces 13 101 11 [1,5,0,4,0,3,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step215453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215454⟩, True.intro⟩, step215455⟩, True.intro⟩, step215456⟩, True.intro⟩, step215457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78044 : Forces 13 101 10 [1,5,0,4,0,3,0,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step138357
  decide +kernel

theorem step36993 : Forces 13 101 9 [1,5,0,4,0,3,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step78039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78040⟩, True.intro⟩, step78041⟩, True.intro⟩, step78042⟩, True.intro⟩, step78043⟩, step78044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16579 : Forces 13 101 8 [1,5,0,4,0,3,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step36987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36988⟩, True.intro⟩, step36989⟩, True.intro⟩, step36990⟩, True.intro⟩, step36991⟩, step36992⟩, step36993⟩, True.intro⟩
  decide +kernel

theorem step36994 : Forces 13 101 9 [1,5,0,4,0,3,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step36995 : Forces 13 101 9 [1,5,8,4,0,3,0,0,7,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c7398314a)] ?_
  decide +kernel

theorem step36996 : Forces 13 101 9 [1,5,0,4,8,3,0,0,7,0,0,2] [] Required := by
  refine priced 9999 [(417,p 0x659314932a94730939441c834618830c2),(416,p 0x659314932992730839439c834618830c2),(834,p 0x64a52839ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step36997 : Forces 13 101 9 [1,5,0,4,0,3,8,0,7,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step78045 : Forces 13 101 10 [1,5,0,4,0,3,0,8,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78046 : Forces 13 101 10 [1,5,9,4,0,3,0,8,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step78047 : Forces 13 101 10 [1,5,0,4,9,3,0,8,7,0,0,2] [] Required := by
  refine priced 9997 [(500,p 0x32c98a48c520a94730939449c834618830c2),(333,p 0x32c98a48c520992730839439c834618830c2),(1500,p 0x325294)] ?_
  decide +kernel

theorem step78048 : Forces 13 101 10 [1,5,0,4,0,3,9,8,7,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0xcb26292294822394824418820c2),(834,p 0x6592d491e314824418820c2),(833,p 0x5ad6)] ?_
  decide +kernel

theorem step78049 : Forces 13 101 10 [1,5,0,4,0,3,0,8,7,9,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138358 : Forces 13 101 11 [1,5,0,4,0,3,0,8,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138359 : Forces 13 101 11 [1,5,10,4,0,3,0,8,7,0,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step138360 : Forces 13 101 11 [1,5,0,4,10,3,0,8,7,0,9,2] [] Required := by
  refine priced 9997 [(500,p 0xc98a48c520a94730939449c834618830c2),(333,p 0xc98a48c520992730839439c834618830c2),(1500,p 0x5294)] ?_
  decide +kernel

theorem step138361 : Forces 13 101 11 [1,5,0,4,0,3,10,8,7,0,9,2] [] Required := by
  refine priced 9997 [(333,p 0xc98a48c5205a8e294626414834618830c2),(667,p 0x32629229481e314824418820c2),(333,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step138362 : Forces 13 101 11 [1,5,0,4,0,3,0,8,7,10,9,2] [] Required := by
  refine priced 10004 [(385,p 0x1528e622414834618830c2),(769,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step78050 : Forces 13 101 10 [1,5,0,4,0,3,0,8,7,0,9,2] [] Required := by
  refine splitGap ?_ step138358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138359⟩, True.intro⟩, step138360⟩, True.intro⟩, step138361⟩, True.intro⟩, True.intro⟩, step138362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36998 : Forces 13 101 9 [1,5,0,4,0,3,0,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step78045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78046⟩, True.intro⟩, step78047⟩, True.intro⟩, step78048⟩, True.intro⟩, True.intro⟩, step78049⟩, step78050⟩, True.intro⟩
  decide +kernel

theorem step78051 : Forces 13 101 10 [1,5,0,4,0,3,0,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78052 : Forces 13 101 10 [1,5,9,4,0,3,0,0,7,8,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step78053 : Forces 13 101 10 [1,5,0,4,9,3,0,0,7,8,0,2] [] Required := by
  refine priced 9999 [(417,p 0x3262d4316932a94730939441c834618830c2),(416,p 0x3262d4316932992730839439c834618830c2),(834,p 0xb5ac39ce),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step78054 : Forces 13 101 10 [1,5,0,4,0,3,9,0,7,8,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a4a0e25061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step78055 : Forces 13 101 10 [1,5,0,4,0,3,0,9,7,8,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138363 : Forces 13 101 11 [1,5,0,4,0,3,0,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138364 : Forces 13 101 11 [1,5,10,4,0,3,0,0,7,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step138365 : Forces 13 101 11 [1,5,0,4,10,3,0,0,7,8,9,2] [] Required := by
  refine collision 3 6 9 11 17 ?_
  decide +kernel

theorem step138366 : Forces 13 101 11 [1,5,0,4,0,3,10,0,7,8,9,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x2a420e21061e394824418820c2)] ?_
  decide +kernel

theorem step138367 : Forces 13 101 11 [1,5,0,4,0,3,0,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step78056 : Forces 13 101 10 [1,5,0,4,0,3,0,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step138363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138364⟩, True.intro⟩, step138365⟩, True.intro⟩, step138366⟩, step138367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36999 : Forces 13 101 9 [1,5,0,4,0,3,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step78051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78052⟩, True.intro⟩, step78053⟩, True.intro⟩, step78054⟩, step78055⟩, True.intro⟩, True.intro⟩, step78056⟩, True.intro⟩
  decide +kernel

theorem step78057 : Forces 13 101 10 [1,5,0,4,0,3,0,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78058 : Forces 13 101 10 [1,5,9,4,0,3,0,0,7,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d120e61a3148)] ?_
  decide +kernel

theorem step78059 : Forces 13 101 10 [1,5,0,4,9,3,0,0,7,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x19314932992730839439c834618830c2),(1250,p 0xa52889e39cc),(1250,p 0x5294)] ?_
  decide +kernel

theorem step78060 : Forces 13 101 10 [1,5,0,4,0,3,9,0,7,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x1931492a4a0e25061e394834418820c2),(1,p 0x1931492a4a0e25061e394824418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step215458 : Forces 13 101 12 [1,5,0,4,0,3,0,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215459 : Forces 13 101 12 [1,5,11,4,0,3,0,9,7,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step215460 : Forces 13 101 12 [1,5,0,4,11,3,0,9,7,0,8,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step308241 : Forces 13 101 13 [1,5,0,4,0,3,11,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step308242 : Forces 13 101 13 [1,5,12,4,0,3,11,9,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step308243 : Forces 13 101 13 [1,5,0,4,12,3,11,9,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step308244 : Forces 13 101 13 [1,5,0,4,0,3,11,9,7,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step215461 : Forces 13 101 12 [1,5,0,4,0,3,11,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step308241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308242⟩, True.intro⟩, step308243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308245 : Forces 13 101 13 [1,5,0,4,0,3,0,9,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308246 : Forces 13 101 13 [1,5,12,4,0,3,0,9,7,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step308247 : Forces 13 101 13 [1,5,0,4,12,3,0,9,7,11,8,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step308248 : Forces 13 101 13 [1,5,0,4,0,3,12,9,7,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step215462 : Forces 13 101 12 [1,5,0,4,0,3,0,9,7,11,8,2] [] Required := by
  refine splitGap ?_ step308245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308246⟩, True.intro⟩, step308247⟩, True.intro⟩, step308248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138368 : Forces 13 101 11 [1,5,0,4,0,3,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step215458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215459⟩, True.intro⟩, step215460⟩, True.intro⟩, step215461⟩, True.intro⟩, True.intro⟩, step215462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78061 : Forces 13 101 10 [1,5,0,4,0,3,0,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138368
  decide +kernel

theorem step215463 : Forces 13 101 12 [1,5,0,4,0,3,0,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215464 : Forces 13 101 12 [1,5,11,4,0,3,0,0,7,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step308249 : Forces 13 101 13 [1,5,0,4,11,3,0,0,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step308250 : Forces 13 101 13 [1,5,12,4,11,3,0,0,7,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step308251 : Forces 13 101 13 [1,5,0,4,11,3,12,0,7,9,8,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step308252 : Forces 13 101 13 [1,5,0,4,11,3,0,12,7,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step215465 : Forces 13 101 12 [1,5,0,4,11,3,0,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step308249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308251⟩, step308252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215466 : Forces 13 101 12 [1,5,0,4,0,3,11,0,7,9,8,2] [] Required := by
  refine priced 10002 [(1111,p 0x2a4a0e25061e394824418820c2),(556,p 0x26420e21061e394824418820c2)] ?_
  decide +kernel

theorem step308253 : Forces 13 101 13 [1,5,0,4,0,3,0,11,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308254 : Forces 13 101 13 [1,5,12,4,0,3,0,11,7,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step308255 : Forces 13 101 13 [1,5,0,4,12,3,0,11,7,9,8,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step308256 : Forces 13 101 13 [1,5,0,4,0,3,12,11,7,9,8,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step215467 : Forces 13 101 12 [1,5,0,4,0,3,0,11,7,9,8,2] [] Required := by
  refine splitGap ?_ step308253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308254⟩, True.intro⟩, step308255⟩, True.intro⟩, step308256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138369 : Forces 13 101 11 [1,5,0,4,0,3,0,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step215463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215464⟩, True.intro⟩, step215465⟩, True.intro⟩, step215466⟩, step215467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78062 : Forces 13 101 10 [1,5,0,4,0,3,0,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step138369
  decide +kernel

theorem step37000 : Forces 13 101 9 [1,5,0,4,0,3,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step78057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78058⟩, True.intro⟩, step78059⟩, True.intro⟩, step78060⟩, step78061⟩, True.intro⟩, step78062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16580 : Forces 13 101 8 [1,5,0,4,0,3,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step36994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36995⟩, True.intro⟩, step36996⟩, True.intro⟩, step36997⟩, step36998⟩, True.intro⟩, step36999⟩, step37000⟩, True.intro⟩
  decide +kernel

end Pure13L101
