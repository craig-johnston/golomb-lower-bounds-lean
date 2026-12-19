import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34802 : Forces 13 101 9 [1,4,0,3,0,7,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step34803 : Forces 13 101 9 [1,4,8,3,0,7,0,0,6,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x65931492a990730f1ca40e51862883142),(208,p 0xcb252925511ce61a2948),(625,p 0xcb252924d11ce61a2948),(1458,p 0x32a94a4933c7398294a),(625,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step34804 : Forces 13 101 9 [1,4,0,3,8,7,0,0,6,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x659314932a92730839439c834618830c2),(834,p 0x19294a2239ce),(833,p 0x64a52839ce)] ?_
  decide +kernel

theorem step34805 : Forces 13 101 9 [1,4,0,3,0,7,8,0,6,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step74301 : Forces 13 101 10 [1,4,0,3,0,7,0,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74302 : Forces 13 101 10 [1,4,9,3,0,7,0,8,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step74303 : Forces 13 101 10 [1,4,0,3,9,7,0,8,6,0,0,2] [] Required := by
  refine priced 9998 [(167,p 0x32c98a48c520c94730939449c834618830c2),(666,p 0x32c98a48c520a92730939439c834618830c2),(1167,p 0x325294)] ?_
  decide +kernel

theorem step74304 : Forces 13 101 10 [1,4,0,3,0,7,9,8,6,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step74305 : Forces 13 101 10 [1,4,0,3,0,7,0,8,6,9,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134026 : Forces 13 101 11 [1,4,0,3,0,7,0,8,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134027 : Forces 13 101 11 [1,4,10,3,0,7,0,8,6,0,9,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step134028 : Forces 13 101 11 [1,4,0,3,10,7,0,8,6,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step302360 : Forces 13 101 13 [1,4,0,3,0,7,10,8,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302361 : Forces 13 101 13 [1,4,12,3,0,7,10,8,6,0,9,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step302362 : Forces 13 101 13 [1,4,0,3,12,7,10,8,6,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step302363 : Forces 13 101 13 [1,4,0,3,0,7,10,8,6,12,9,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step210048 : Forces 13 101 12 [1,4,0,3,0,7,10,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step302360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302361⟩, True.intro⟩, step302362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134029 : Forces 13 101 11 [1,4,0,3,0,7,10,8,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step210048
  decide +kernel

theorem step134030 : Forces 13 101 11 [1,4,0,3,0,7,0,8,6,10,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834518828c2),(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step74306 : Forces 13 101 10 [1,4,0,3,0,7,0,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step134026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134027⟩, True.intro⟩, step134028⟩, True.intro⟩, step134029⟩, True.intro⟩, True.intro⟩, step134030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34806 : Forces 13 101 9 [1,4,0,3,0,7,0,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step74301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74302⟩, True.intro⟩, step74303⟩, True.intro⟩, step74304⟩, True.intro⟩, True.intro⟩, step74305⟩, step74306⟩, True.intro⟩
  decide +kernel

theorem step74307 : Forces 13 101 10 [1,4,0,3,0,7,0,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74308 : Forces 13 101 10 [1,4,9,3,0,7,0,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step74309 : Forces 13 101 10 [1,4,0,3,9,7,0,0,6,8,0,2] [] Required := by
  refine priced 17 [(1,p 0x3262d4316932a92730839439c834518828c2),(1,p 0x3262d431692a990730739439c82c418820c2)] ?_
  decide +kernel

theorem step74310 : Forces 13 101 10 [1,4,0,3,0,7,9,0,6,8,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74311 : Forces 13 101 10 [1,4,0,3,0,7,0,9,6,8,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134031 : Forces 13 101 11 [1,4,0,3,0,7,0,0,6,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134032 : Forces 13 101 11 [1,4,10,3,0,7,0,0,6,8,9,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step134033 : Forces 13 101 11 [1,4,0,3,10,7,0,0,6,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step134034 : Forces 13 101 11 [1,4,0,3,0,7,10,0,6,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step134035 : Forces 13 101 11 [1,4,0,3,0,7,0,10,6,8,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834518828c2),(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step74312 : Forces 13 101 10 [1,4,0,3,0,7,0,0,6,8,9,2] [] Required := by
  refine splitGap ?_ step134031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134032⟩, True.intro⟩, step134033⟩, True.intro⟩, step134034⟩, step134035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34807 : Forces 13 101 9 [1,4,0,3,0,7,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step74307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74308⟩, True.intro⟩, step74309⟩, True.intro⟩, step74310⟩, step74311⟩, True.intro⟩, True.intro⟩, step74312⟩, True.intro⟩
  decide +kernel

theorem step74313 : Forces 13 101 10 [1,4,0,3,0,7,0,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74314 : Forces 13 101 10 [1,4,9,3,0,7,0,0,6,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step210049 : Forces 13 101 12 [1,4,0,3,9,7,0,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step210050 : Forces 13 101 12 [1,4,11,3,9,7,0,0,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step376596 : Forces 13 101 14 [1,4,0,3,9,7,11,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step376597 : Forces 13 101 14 [1,4,13,3,9,7,11,0,6,0,8,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step376598 : Forces 13 101 14 [1,4,0,3,9,7,11,13,6,0,8,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step376599 : Forces 13 101 14 [1,4,0,3,9,7,11,0,6,13,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step302364 : Forces 13 101 13 [1,4,0,3,9,7,11,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step376596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376598⟩, True.intro⟩, step376599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210051 : Forces 13 101 12 [1,4,0,3,9,7,11,0,6,0,8,2] [] Required := by
  refine advance 3 5 ?_ step302364
  decide +kernel

theorem step210052 : Forces 13 101 12 [1,4,0,3,9,7,0,11,6,0,8,2] [] Required := by
  refine priced 33 [(2,p 0xc98a48c520a92730839441c834618830c2),(1,p 0xc98a48c520a92730839441c82c518828c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step210053 : Forces 13 101 12 [1,4,0,3,9,7,0,0,6,11,8,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step134036 : Forces 13 101 11 [1,4,0,3,9,7,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step210049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210051⟩, step210052⟩, True.intro⟩, step210053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74315 : Forces 13 101 10 [1,4,0,3,9,7,0,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134036
  decide +kernel

theorem step210054 : Forces 13 101 12 [1,4,0,3,0,7,9,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step210055 : Forces 13 101 12 [1,4,11,3,0,7,9,0,6,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step302365 : Forces 13 101 13 [1,4,0,3,11,7,9,0,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302366 : Forces 13 101 13 [1,4,12,3,11,7,9,0,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step302367 : Forces 13 101 13 [1,4,0,3,11,7,9,12,6,0,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step302368 : Forces 13 101 13 [1,4,0,3,11,7,9,0,6,12,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step210056 : Forces 13 101 12 [1,4,0,3,11,7,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step302365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302367⟩, True.intro⟩, step302368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302369 : Forces 13 101 13 [1,4,0,3,0,7,9,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302370 : Forces 13 101 13 [1,4,12,3,0,7,9,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step302371 : Forces 13 101 13 [1,4,0,3,12,7,9,11,6,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step302372 : Forces 13 101 13 [1,4,0,3,0,7,9,11,6,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step210057 : Forces 13 101 12 [1,4,0,3,0,7,9,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step302369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302370⟩, True.intro⟩, step302371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302373 : Forces 13 101 13 [1,4,0,3,0,7,9,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302374 : Forces 13 101 13 [1,4,12,3,0,7,9,0,6,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step302375 : Forces 13 101 13 [1,4,0,3,12,7,9,0,6,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step302376 : Forces 13 101 13 [1,4,0,3,0,7,9,12,6,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step210058 : Forces 13 101 12 [1,4,0,3,0,7,9,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step302373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302374⟩, True.intro⟩, step302375⟩, True.intro⟩, True.intro⟩, step302376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134037 : Forces 13 101 11 [1,4,0,3,0,7,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step210054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210055⟩, True.intro⟩, step210056⟩, True.intro⟩, True.intro⟩, step210057⟩, True.intro⟩, step210058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74316 : Forces 13 101 10 [1,4,0,3,0,7,9,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134037
  decide +kernel

theorem step210059 : Forces 13 101 12 [1,4,0,3,0,7,0,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210060 : Forces 13 101 12 [1,4,11,3,0,7,0,9,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step302377 : Forces 13 101 13 [1,4,0,3,11,7,0,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step302378 : Forces 13 101 13 [1,4,12,3,11,7,0,9,6,0,8,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step302379 : Forces 13 101 13 [1,4,0,3,11,7,12,9,6,0,8,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step302380 : Forces 13 101 13 [1,4,0,3,11,7,0,9,6,12,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step210061 : Forces 13 101 12 [1,4,0,3,11,7,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step302377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302379⟩, True.intro⟩, True.intro⟩, step302380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302381 : Forces 13 101 13 [1,4,0,3,0,7,11,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302382 : Forces 13 101 13 [1,4,12,3,0,7,11,9,6,0,8,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step302383 : Forces 13 101 13 [1,4,0,3,12,7,11,9,6,0,8,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step302384 : Forces 13 101 13 [1,4,0,3,0,7,11,9,6,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step210062 : Forces 13 101 12 [1,4,0,3,0,7,11,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step302381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302382⟩, True.intro⟩, step302383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302385 : Forces 13 101 13 [1,4,0,3,0,7,0,9,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302386 : Forces 13 101 13 [1,4,12,3,0,7,0,9,6,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step302387 : Forces 13 101 13 [1,4,0,3,12,7,0,9,6,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step302388 : Forces 13 101 13 [1,4,0,3,0,7,12,9,6,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step210063 : Forces 13 101 12 [1,4,0,3,0,7,0,9,6,11,8,2] [] Required := by
  refine splitGap ?_ step302385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302386⟩, True.intro⟩, step302387⟩, True.intro⟩, step302388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134038 : Forces 13 101 11 [1,4,0,3,0,7,0,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step210059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210060⟩, True.intro⟩, step210061⟩, True.intro⟩, step210062⟩, True.intro⟩, True.intro⟩, step210063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74317 : Forces 13 101 10 [1,4,0,3,0,7,0,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134038
  decide +kernel

theorem step210064 : Forces 13 101 12 [1,4,0,3,0,7,0,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210065 : Forces 13 101 12 [1,4,11,3,0,7,0,0,6,9,8,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step302389 : Forces 13 101 13 [1,4,0,3,11,7,0,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step302390 : Forces 13 101 13 [1,4,12,3,11,7,0,0,6,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step302391 : Forces 13 101 13 [1,4,0,3,11,7,12,0,6,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step302392 : Forces 13 101 13 [1,4,0,3,11,7,0,12,6,9,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step210066 : Forces 13 101 12 [1,4,0,3,11,7,0,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step302389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302391⟩, step302392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302393 : Forces 13 101 13 [1,4,0,3,0,7,11,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302394 : Forces 13 101 13 [1,4,12,3,0,7,11,0,6,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step302395 : Forces 13 101 13 [1,4,0,3,12,7,11,0,6,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step302396 : Forces 13 101 13 [1,4,0,3,0,7,11,12,6,9,8,2] [] Required := by
  refine collision 6 8 8 11 23 ?_
  decide +kernel

theorem step210067 : Forces 13 101 12 [1,4,0,3,0,7,11,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step302393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302394⟩, True.intro⟩, step302395⟩, True.intro⟩, True.intro⟩, step302396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210068 : Forces 13 101 12 [1,4,0,3,0,7,0,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step134039 : Forces 13 101 11 [1,4,0,3,0,7,0,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step210064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210065⟩, True.intro⟩, step210066⟩, True.intro⟩, step210067⟩, step210068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74318 : Forces 13 101 10 [1,4,0,3,0,7,0,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step134039
  decide +kernel

theorem step34808 : Forces 13 101 9 [1,4,0,3,0,7,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step74313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74314⟩, True.intro⟩, step74315⟩, True.intro⟩, step74316⟩, step74317⟩, True.intro⟩, step74318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15495 : Forces 13 101 8 [1,4,0,3,0,7,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step34802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34803⟩, True.intro⟩, step34804⟩, True.intro⟩, step34805⟩, step34806⟩, True.intro⟩, step34807⟩, step34808⟩, True.intro⟩
  decide +kernel

theorem step34809 : Forces 13 101 9 [1,4,0,3,0,0,7,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step34810 : Forces 13 101 9 [1,4,8,3,0,0,7,0,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step34811 : Forces 13 101 9 [1,4,0,3,8,0,7,0,6,0,0,2] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step34812 : Forces 13 101 9 [1,4,0,3,0,8,7,0,6,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step74319 : Forces 13 101 10 [1,4,0,3,0,0,7,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step74320 : Forces 13 101 10 [1,4,9,3,0,0,7,8,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step74321 : Forces 13 101 10 [1,4,0,3,9,0,7,8,6,0,0,2] [] Required := by
  refine priced 10006 [(127,p 0x32c98a48c520628e549314498844718838c2),(632,p 0x32c98a48c520528e4c831439882c518828c2),(254,p 0x32c98a48a520528e4c731431882c518828c2)] ?_
  decide +kernel

theorem step74322 : Forces 13 101 10 [1,4,0,3,0,9,7,8,6,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step74323 : Forces 13 101 10 [1,4,0,3,0,0,7,8,6,9,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step134040 : Forces 13 101 11 [1,4,0,3,0,0,7,8,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step134041 : Forces 13 101 11 [1,4,10,3,0,0,7,8,6,0,9,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step134042 : Forces 13 101 11 [1,4,0,3,10,0,7,8,6,0,9,2] [] Required := by
  refine priced 99 [(1,p 0xc98a48c520628e54931449883c618830c2),(8,p 0xc98a48c520528e4c831441882c518828c2),(2,p 0x5ca524318c2c418820c2)] ?_
  decide +kernel

theorem step302397 : Forces 13 101 13 [1,4,0,3,0,10,7,8,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302398 : Forces 13 101 13 [1,4,12,3,0,10,7,8,6,0,9,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step302399 : Forces 13 101 13 [1,4,0,3,12,10,7,8,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step302400 : Forces 13 101 13 [1,4,0,3,0,10,7,8,6,12,9,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step210069 : Forces 13 101 12 [1,4,0,3,0,10,7,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step302397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302398⟩, True.intro⟩, step302399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134043 : Forces 13 101 11 [1,4,0,3,0,10,7,8,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step210069
  decide +kernel

theorem step134044 : Forces 13 101 11 [1,4,0,3,0,0,7,8,6,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step74324 : Forces 13 101 10 [1,4,0,3,0,0,7,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step134040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134041⟩, True.intro⟩, step134042⟩, step134043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34813 : Forces 13 101 9 [1,4,0,3,0,0,7,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step74319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74320⟩, True.intro⟩, step74321⟩, step74322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74323⟩, step74324⟩, True.intro⟩
  decide +kernel

theorem step34814 : Forces 13 101 9 [1,4,0,3,0,0,7,0,6,8,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step74325 : Forces 13 101 10 [1,4,0,3,0,0,7,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step74326 : Forces 13 101 10 [1,4,9,3,0,0,7,0,6,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x3252924c841c79a2948),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step210070 : Forces 13 101 12 [1,4,0,3,9,0,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step210071 : Forces 13 101 12 [1,4,11,3,9,0,7,0,6,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step376600 : Forces 13 101 14 [1,4,0,3,9,11,7,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step376601 : Forces 13 101 14 [1,4,13,3,9,11,7,0,6,0,8,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step376602 : Forces 13 101 14 [1,4,0,3,9,11,7,13,6,0,8,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step376603 : Forces 13 101 14 [1,4,0,3,9,11,7,0,6,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step302401 : Forces 13 101 13 [1,4,0,3,9,11,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step376600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376602⟩, True.intro⟩, step376603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210072 : Forces 13 101 12 [1,4,0,3,9,11,7,0,6,0,8,2] [] Required := by
  refine advance 3 5 ?_ step302401
  decide +kernel

theorem step210073 : Forces 13 101 12 [1,4,0,3,9,0,7,11,6,0,8,2] [] Required := by
  refine priced 10000 [(270,p 0xc98a48c520528e4c9314418834518828c2),(541,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044731439882c518828c2)] ?_
  decide +kernel

theorem step376604 : Forces 13 101 14 [1,4,0,3,9,0,7,0,6,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step376605 : Forces 13 101 14 [1,4,13,3,9,0,7,0,6,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step376606 : Forces 13 101 14 [1,4,0,3,9,13,7,0,6,11,8,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step376607 : Forces 13 101 14 [1,4,0,3,9,0,7,13,6,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step302402 : Forces 13 101 13 [1,4,0,3,9,0,7,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step376604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376605⟩, True.intro⟩, True.intro⟩, step376606⟩, True.intro⟩, step376607⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210074 : Forces 13 101 12 [1,4,0,3,9,0,7,0,6,11,8,2] [] Required := by
  refine advance 3 5 ?_ step302402
  decide +kernel

theorem step134045 : Forces 13 101 11 [1,4,0,3,9,0,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step210070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210071⟩, True.intro⟩, True.intro⟩, step210072⟩, True.intro⟩, step210073⟩, True.intro⟩, step210074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74327 : Forces 13 101 10 [1,4,0,3,9,0,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134045
  decide +kernel

theorem step210075 : Forces 13 101 12 [1,4,0,3,0,9,7,0,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step210076 : Forces 13 101 12 [1,4,11,3,0,9,7,0,6,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step302403 : Forces 13 101 13 [1,4,0,3,11,9,7,0,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step302404 : Forces 13 101 13 [1,4,12,3,11,9,7,0,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step302405 : Forces 13 101 13 [1,4,0,3,11,9,7,12,6,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step302406 : Forces 13 101 13 [1,4,0,3,11,9,7,0,6,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step210077 : Forces 13 101 12 [1,4,0,3,11,9,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step302403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302405⟩, True.intro⟩, step302406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302407 : Forces 13 101 13 [1,4,0,3,0,9,7,11,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302408 : Forces 13 101 13 [1,4,12,3,0,9,7,11,6,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step302409 : Forces 13 101 13 [1,4,0,3,12,9,7,11,6,0,8,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step302410 : Forces 13 101 13 [1,4,0,3,0,9,7,11,6,12,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step210078 : Forces 13 101 12 [1,4,0,3,0,9,7,11,6,0,8,2] [] Required := by
  refine splitGap ?_ step302407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302408⟩, True.intro⟩, step302409⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302411 : Forces 13 101 13 [1,4,0,3,0,9,7,0,6,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302412 : Forces 13 101 13 [1,4,12,3,0,9,7,0,6,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step302413 : Forces 13 101 13 [1,4,0,3,12,9,7,0,6,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step302414 : Forces 13 101 13 [1,4,0,3,0,9,7,12,6,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step210079 : Forces 13 101 12 [1,4,0,3,0,9,7,0,6,11,8,2] [] Required := by
  refine splitGap ?_ step302411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302412⟩, True.intro⟩, step302413⟩, True.intro⟩, True.intro⟩, step302414⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134046 : Forces 13 101 11 [1,4,0,3,0,9,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step210075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210076⟩, True.intro⟩, step210077⟩, True.intro⟩, True.intro⟩, step210078⟩, True.intro⟩, step210079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74328 : Forces 13 101 10 [1,4,0,3,0,9,7,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134046
  decide +kernel

theorem step210080 : Forces 13 101 12 [1,4,0,3,0,0,7,9,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210081 : Forces 13 101 12 [1,4,11,3,0,0,7,9,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step210082 : Forces 13 101 12 [1,4,0,3,11,0,7,9,6,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831441882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step302415 : Forces 13 101 13 [1,4,0,3,0,11,7,9,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302416 : Forces 13 101 13 [1,4,12,3,0,11,7,9,6,0,8,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step302417 : Forces 13 101 13 [1,4,0,3,12,11,7,9,6,0,8,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step302418 : Forces 13 101 13 [1,4,0,3,0,11,7,9,6,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step210083 : Forces 13 101 12 [1,4,0,3,0,11,7,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step302415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302416⟩, True.intro⟩, step302417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210084 : Forces 13 101 12 [1,4,0,3,0,0,7,9,6,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step134047 : Forces 13 101 11 [1,4,0,3,0,0,7,9,6,0,8,2] [] Required := by
  refine splitGap ?_ step210080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210081⟩, True.intro⟩, step210082⟩, step210083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74329 : Forces 13 101 10 [1,4,0,3,0,0,7,9,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134047
  decide +kernel

theorem step210085 : Forces 13 101 12 [1,4,0,3,0,0,7,0,6,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step210086 : Forces 13 101 12 [1,4,11,3,0,0,7,0,6,9,8,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step302419 : Forces 13 101 13 [1,4,0,3,11,0,7,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step302420 : Forces 13 101 13 [1,4,12,3,11,0,7,0,6,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step302421 : Forces 13 101 13 [1,4,0,3,11,12,7,0,6,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step302422 : Forces 13 101 13 [1,4,0,3,11,0,7,12,6,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step210087 : Forces 13 101 12 [1,4,0,3,11,0,7,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step302419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302420⟩, True.intro⟩, True.intro⟩, step302421⟩, True.intro⟩, step302422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302423 : Forces 13 101 13 [1,4,0,3,0,11,7,0,6,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step302424 : Forces 13 101 13 [1,4,12,3,0,11,7,0,6,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step302425 : Forces 13 101 13 [1,4,0,3,12,11,7,0,6,9,8,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step302426 : Forces 13 101 13 [1,4,0,3,0,11,7,12,6,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step210088 : Forces 13 101 12 [1,4,0,3,0,11,7,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step302423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302424⟩, True.intro⟩, step302425⟩, True.intro⟩, True.intro⟩, step302426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210089 : Forces 13 101 12 [1,4,0,3,0,0,7,11,6,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step134048 : Forces 13 101 11 [1,4,0,3,0,0,7,0,6,9,8,2] [] Required := by
  refine splitGap ?_ step210085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210086⟩, True.intro⟩, step210087⟩, step210088⟩, True.intro⟩, step210089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74330 : Forces 13 101 10 [1,4,0,3,0,0,7,0,6,9,8,2] [] Required := by
  refine advance 10 12 ?_ step134048
  decide +kernel

theorem step34815 : Forces 13 101 9 [1,4,0,3,0,0,7,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step74325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74326⟩, True.intro⟩, step74327⟩, step74328⟩, True.intro⟩, step74329⟩, True.intro⟩, step74330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15496 : Forces 13 101 8 [1,4,0,3,0,0,7,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step34809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34810⟩, True.intro⟩, step34811⟩, step34812⟩, True.intro⟩, step34813⟩, True.intro⟩, step34814⟩, step34815⟩, True.intro⟩
  decide +kernel

theorem step34816 : Forces 13 101 9 [1,4,0,3,0,0,0,7,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step34817 : Forces 13 101 9 [1,4,8,3,0,0,0,7,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step34818 : Forces 13 101 9 [1,4,0,3,8,0,0,7,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step74331 : Forces 13 101 10 [1,4,0,3,0,8,0,7,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74332 : Forces 13 101 10 [1,4,9,3,0,8,0,7,6,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step74333 : Forces 13 101 10 [1,4,0,3,9,8,0,7,6,0,0,2] [] Required := by
  refine priced 9998 [(167,p 0x32c98a48c520c94730939449c834618830c2),(666,p 0x32c98a48c520a92730939439c834618830c2),(1167,p 0x325294)] ?_
  decide +kernel

theorem step74334 : Forces 13 101 10 [1,4,0,3,0,8,9,7,6,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step74335 : Forces 13 101 10 [1,4,0,3,0,8,0,7,6,9,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134049 : Forces 13 101 11 [1,4,0,3,0,8,0,7,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134050 : Forces 13 101 11 [1,4,10,3,0,8,0,7,6,0,9,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step134051 : Forces 13 101 11 [1,4,0,3,10,8,0,7,6,0,9,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step302427 : Forces 13 101 13 [1,4,0,3,0,8,10,7,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302428 : Forces 13 101 13 [1,4,12,3,0,8,10,7,6,0,9,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step302429 : Forces 13 101 13 [1,4,0,3,12,8,10,7,6,0,9,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step302430 : Forces 13 101 13 [1,4,0,3,0,8,10,7,6,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step210090 : Forces 13 101 12 [1,4,0,3,0,8,10,7,6,0,9,2] [] Required := by
  refine splitGap ?_ step302427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302428⟩, True.intro⟩, step302429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134052 : Forces 13 101 11 [1,4,0,3,0,8,10,7,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step210090
  decide +kernel

theorem step134053 : Forces 13 101 11 [1,4,0,3,0,8,0,7,6,10,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834518828c2),(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step74336 : Forces 13 101 10 [1,4,0,3,0,8,0,7,6,0,9,2] [] Required := by
  refine splitGap ?_ step134049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134050⟩, True.intro⟩, step134051⟩, True.intro⟩, step134052⟩, True.intro⟩, True.intro⟩, step134053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34819 : Forces 13 101 9 [1,4,0,3,0,8,0,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step74331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74332⟩, True.intro⟩, step74333⟩, True.intro⟩, step74334⟩, True.intro⟩, True.intro⟩, step74335⟩, step74336⟩, True.intro⟩
  decide +kernel

theorem step74337 : Forces 13 101 10 [1,4,0,3,0,0,8,7,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step74338 : Forces 13 101 10 [1,4,9,3,0,0,8,7,6,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step74339 : Forces 13 101 10 [1,4,0,3,9,0,8,7,6,0,0,2] [] Required := by
  refine priced 10006 [(127,p 0x32c98a48c520628e549314498844718838c2),(632,p 0x32c98a48c520528e4c831439882c518828c2),(254,p 0x32c98a48a520528e4c731431882c518828c2)] ?_
  decide +kernel

theorem step74340 : Forces 13 101 10 [1,4,0,3,0,9,8,7,6,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step74341 : Forces 13 101 10 [1,4,0,3,0,0,8,7,6,9,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step134054 : Forces 13 101 11 [1,4,0,3,0,0,8,7,6,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step134055 : Forces 13 101 11 [1,4,10,3,0,0,8,7,6,0,9,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step134056 : Forces 13 101 11 [1,4,0,3,10,0,8,7,6,0,9,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step302431 : Forces 13 101 13 [1,4,0,3,0,10,8,7,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302432 : Forces 13 101 13 [1,4,12,3,0,10,8,7,6,0,9,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step302433 : Forces 13 101 13 [1,4,0,3,12,10,8,7,6,0,9,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step302434 : Forces 13 101 13 [1,4,0,3,0,10,8,7,6,12,9,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step210091 : Forces 13 101 12 [1,4,0,3,0,10,8,7,6,0,9,2] [] Required := by
  refine splitGap ?_ step302431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302432⟩, True.intro⟩, step302433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134057 : Forces 13 101 11 [1,4,0,3,0,10,8,7,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step210091
  decide +kernel

theorem step134058 : Forces 13 101 11 [1,4,0,3,0,0,8,7,6,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step74342 : Forces 13 101 10 [1,4,0,3,0,0,8,7,6,0,9,2] [] Required := by
  refine splitGap ?_ step134054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134055⟩, True.intro⟩, step134056⟩, step134057⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34820 : Forces 13 101 9 [1,4,0,3,0,0,8,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step74337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74338⟩, True.intro⟩, step74339⟩, step74340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74341⟩, step74342⟩, True.intro⟩
  decide +kernel

theorem step34821 : Forces 13 101 9 [1,4,0,3,0,0,0,7,6,8,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step74343 : Forces 13 101 10 [1,4,0,3,0,0,0,7,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step74344 : Forces 13 101 10 [1,4,9,3,0,0,0,7,6,0,8,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step74345 : Forces 13 101 10 [1,4,0,3,9,0,0,7,6,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step210092 : Forces 13 101 12 [1,4,0,3,0,9,0,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210093 : Forces 13 101 12 [1,4,11,3,0,9,0,7,6,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48a520992730d18a40a51852882942),(1,p 0xa94a4911ce6162948)] ?_
  decide +kernel

theorem step210094 : Forces 13 101 12 [1,4,0,3,11,9,0,7,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step302435 : Forces 13 101 13 [1,4,0,3,0,9,11,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302436 : Forces 13 101 13 [1,4,12,3,0,9,11,7,6,0,8,2] [] Required := by
  refine collision 0 4 5 7 20 ?_
  decide +kernel

theorem step302437 : Forces 13 101 13 [1,4,0,3,12,9,11,7,6,0,8,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step302438 : Forces 13 101 13 [1,4,0,3,0,9,11,7,6,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step210095 : Forces 13 101 12 [1,4,0,3,0,9,11,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step302435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302436⟩, True.intro⟩, step302437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210096 : Forces 13 101 12 [1,4,0,3,0,9,0,7,6,11,8,2] [] Required := by
  refine priced 9 [(1,p 0x1524e61e39482c518828c2)] ?_
  decide +kernel

theorem step134059 : Forces 13 101 11 [1,4,0,3,0,9,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step210092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210093⟩, True.intro⟩, step210094⟩, True.intro⟩, step210095⟩, True.intro⟩, True.intro⟩, step210096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74346 : Forces 13 101 10 [1,4,0,3,0,9,0,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134059
  decide +kernel

theorem step210097 : Forces 13 101 12 [1,4,0,3,0,0,9,7,6,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210098 : Forces 13 101 12 [1,4,11,3,0,0,9,7,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step210099 : Forces 13 101 12 [1,4,0,3,11,0,9,7,6,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831441882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step302439 : Forces 13 101 13 [1,4,0,3,0,11,9,7,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302440 : Forces 13 101 13 [1,4,12,3,0,11,9,7,6,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step302441 : Forces 13 101 13 [1,4,0,3,12,11,9,7,6,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step302442 : Forces 13 101 13 [1,4,0,3,0,11,9,7,6,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step210100 : Forces 13 101 12 [1,4,0,3,0,11,9,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step302439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302440⟩, True.intro⟩, step302441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210101 : Forces 13 101 12 [1,4,0,3,0,0,9,7,6,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step134060 : Forces 13 101 11 [1,4,0,3,0,0,9,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step210097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210098⟩, True.intro⟩, step210099⟩, step210100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74347 : Forces 13 101 10 [1,4,0,3,0,0,9,7,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134060
  decide +kernel

theorem step74348 : Forces 13 101 10 [1,4,0,3,0,0,0,7,6,9,8,2] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step34822 : Forces 13 101 9 [1,4,0,3,0,0,0,7,6,0,8,2] [] Required := by
  refine splitGap ?_ step74343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74344⟩, True.intro⟩, step74345⟩, step74346⟩, step74347⟩, True.intro⟩, True.intro⟩, step74348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15497 : Forces 13 101 8 [1,4,0,3,0,0,0,7,6,0,0,2] [] Required := by
  refine splitGap ?_ step34816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34817⟩, True.intro⟩, step34818⟩, step34819⟩, step34820⟩, True.intro⟩, True.intro⟩, step34821⟩, step34822⟩, True.intro⟩
  decide +kernel

end Pure13L101
