import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38334 : Forces 13 101 9 [1,5,0,0,7,0,3,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step80370 : Forces 13 101 10 [1,5,8,0,7,0,3,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step80371 : Forces 13 101 10 [1,5,8,9,7,0,3,0,4,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a493250722398a),(1,p 0x32c94a493250722398a)] ?_
  decide +kernel

theorem step141052 : Forces 13 101 11 [1,5,8,0,7,9,3,0,4,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step141053 : Forces 13 101 11 [1,5,8,10,7,9,3,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a),(1,p 0xcb262924c941c420c),(1,p 0x19314a26420e)] ?_
  decide +kernel

theorem step141054 : Forces 13 101 11 [1,5,8,0,7,9,3,10,4,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step141055 : Forces 13 101 11 [1,5,8,0,7,9,3,0,4,10,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step141056 : Forces 13 101 11 [1,5,8,0,7,9,3,0,4,0,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step80372 : Forces 13 101 10 [1,5,8,0,7,9,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step141052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141054⟩, True.intro⟩, step141055⟩, step141056⟩, True.intro⟩
  decide +kernel

theorem step80373 : Forces 13 101 10 [1,5,8,0,7,0,3,9,4,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step80374 : Forces 13 101 10 [1,5,8,0,7,0,3,0,4,9,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step141057 : Forces 13 101 11 [1,5,8,0,7,0,3,0,4,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step141058 : Forces 13 101 11 [1,5,8,10,7,0,3,0,4,0,9,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step141059 : Forces 13 101 11 [1,5,8,0,7,10,3,0,4,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step141060 : Forces 13 101 11 [1,5,8,0,7,0,3,10,4,0,9,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step141061 : Forces 13 101 11 [1,5,8,0,7,0,3,0,4,10,9,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step80375 : Forces 13 101 10 [1,5,8,0,7,0,3,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step141057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141058⟩, True.intro⟩, step141059⟩, True.intro⟩, step141060⟩, True.intro⟩, step141061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38335 : Forces 13 101 9 [1,5,8,0,7,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step80370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80371⟩, True.intro⟩, step80372⟩, True.intro⟩, step80373⟩, True.intro⟩, step80374⟩, step80375⟩, True.intro⟩
  decide +kernel

theorem step80376 : Forces 13 101 10 [1,5,0,8,7,0,3,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step80377 : Forces 13 101 10 [1,5,9,8,7,0,3,0,4,0,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step80378 : Forces 13 101 10 [1,5,0,8,7,9,3,0,4,0,0,2] [] Required := by
  refine priced 51 [(2,p 0x32c98a499310714830a4144a083c718838c2),(3,p 0xcb262924c941c420c2c418820c2)] ?_
  decide +kernel

theorem step80379 : Forces 13 101 10 [1,5,0,8,7,0,3,9,4,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x32c98a48c520628e4c9314418834518828c2),(1667,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step80380 : Forces 13 101 10 [1,5,0,8,7,0,3,0,4,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d431692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step141062 : Forces 13 101 11 [1,5,0,8,7,0,3,0,4,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step141063 : Forces 13 101 11 [1,5,10,8,7,0,3,0,4,0,9,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step141064 : Forces 13 101 11 [1,5,0,8,7,10,3,0,4,0,9,2] [] Required := by
  refine priced 10005 [(455,p 0xc98a49931071483094144a083c718838c2),(454,p 0x3262924c941c420c2c418820c2),(1364,p 0x5294)] ?_
  decide +kernel

theorem step141065 : Forces 13 101 11 [1,5,0,8,7,0,3,10,4,0,9,2] [] Required := by
  refine priced 33 [(1,p 0xc98a48c520628e4c931441883c518828c2),(1,p 0xc98a48c520628e4c931439882c518828c2),(1,p 0xc98a48b520528e4c931439882c518828c2)] ?_
  decide +kernel

theorem step141066 : Forces 13 101 11 [1,5,0,8,7,0,3,0,4,10,9,2] [] Required := by
  refine priced 7 [(1,p 0x2a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step80381 : Forces 13 101 10 [1,5,0,8,7,0,3,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step141062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141063⟩, True.intro⟩, True.intro⟩, step141064⟩, True.intro⟩, step141065⟩, True.intro⟩, step141066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38336 : Forces 13 101 9 [1,5,0,8,7,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step80376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80377⟩, True.intro⟩, True.intro⟩, step80378⟩, True.intro⟩, step80379⟩, True.intro⟩, step80380⟩, step80381⟩, True.intro⟩
  decide +kernel

theorem step80382 : Forces 13 101 10 [1,5,0,0,7,8,3,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step80383 : Forces 13 101 10 [1,5,9,0,7,8,3,0,4,0,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80384 : Forces 13 101 10 [1,5,0,9,7,8,3,0,4,0,0,2] [] Required := by
  refine priced 51 [(2,p 0x32c98a499310714830a4144a083c718838c2),(3,p 0xcb262924c941c420c2c418820c2)] ?_
  decide +kernel

theorem step80385 : Forces 13 101 10 [1,5,0,0,7,8,3,9,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step141067 : Forces 13 101 11 [1,5,0,0,7,8,3,0,4,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step141068 : Forces 13 101 11 [1,5,10,0,7,8,3,0,4,9,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step141069 : Forces 13 101 11 [1,5,0,10,7,8,3,0,4,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step141070 : Forces 13 101 11 [1,5,0,0,7,8,3,10,4,9,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step141071 : Forces 13 101 11 [1,5,0,0,7,8,3,0,4,9,10,2] [] Required := by
  refine priced 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step80386 : Forces 13 101 10 [1,5,0,0,7,8,3,0,4,9,0,2] [] Required := by
  refine splitGap ?_ step141067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141068⟩, step141069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141070⟩, True.intro⟩, True.intro⟩, step141071⟩, True.intro⟩
  decide +kernel

theorem step80387 : Forces 13 101 10 [1,5,0,0,7,8,3,0,4,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step38337 : Forces 13 101 9 [1,5,0,0,7,8,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step80382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80383⟩, step80384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80385⟩, True.intro⟩, step80386⟩, step80387⟩, True.intro⟩
  decide +kernel

theorem step38338 : Forces 13 101 9 [1,5,0,0,7,0,3,8,4,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x659314918a40c51c992628f2c518828c2),(1,p 0x659314914a40a51c992628f2c518828c2),(2,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step80388 : Forces 13 101 10 [1,5,0,0,7,0,3,0,4,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step141072 : Forces 13 101 11 [1,5,9,0,7,0,3,0,4,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step141073 : Forces 13 101 11 [1,5,9,10,7,0,3,0,4,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b493250722398a),(1,p 0xc98b513250722398a)] ?_
  decide +kernel

theorem step218703 : Forces 13 101 12 [1,5,9,0,7,10,3,0,4,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step218704 : Forces 13 101 12 [1,5,9,11,7,10,3,0,4,8,0,2] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step218705 : Forces 13 101 12 [1,5,9,0,7,10,3,11,4,8,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step218706 : Forces 13 101 12 [1,5,9,0,7,10,3,0,4,8,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step141074 : Forces 13 101 11 [1,5,9,0,7,10,3,0,4,8,0,2] [] Required := by
  refine splitGap ?_ step218703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218705⟩, True.intro⟩, True.intro⟩, step218706⟩, True.intro⟩
  decide +kernel

theorem step141075 : Forces 13 101 11 [1,5,9,0,7,0,3,10,4,8,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step141076 : Forces 13 101 11 [1,5,9,0,7,0,3,0,4,8,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step80389 : Forces 13 101 10 [1,5,9,0,7,0,3,0,4,8,0,2] [] Required := by
  refine splitGap ?_ step141072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141073⟩, True.intro⟩, step141074⟩, True.intro⟩, step141075⟩, True.intro⟩, True.intro⟩, step141076⟩, True.intro⟩
  decide +kernel

theorem step80390 : Forces 13 101 10 [1,5,0,9,7,0,3,0,4,8,0,2] [] Required := by
  refine priced 10003 [(714,p 0x3262d431692a520e4c731439882c418820c2),(715,p 0x3262d431692a520e3c731439882c418820c2)] ?_
  decide +kernel

theorem step80391 : Forces 13 101 10 [1,5,0,0,7,9,3,0,4,8,0,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step80392 : Forces 13 101 10 [1,5,0,0,7,0,3,9,4,8,0,2] [] Required := by
  refine collision 6 8 8 10 12 ?_
  decide +kernel

theorem step80393 : Forces 13 101 10 [1,5,0,0,7,0,3,0,4,8,9,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step38339 : Forces 13 101 9 [1,5,0,0,7,0,3,0,4,8,0,2] [] Required := by
  refine splitGap ?_ step80388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80389⟩, step80390⟩, True.intro⟩, step80391⟩, True.intro⟩, step80392⟩, True.intro⟩, True.intro⟩, step80393⟩, True.intro⟩
  decide +kernel

theorem step80394 : Forces 13 101 10 [1,5,0,0,7,0,3,0,4,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step218707 : Forces 13 101 12 [1,5,9,0,7,0,3,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step218708 : Forces 13 101 12 [1,5,9,11,7,0,3,0,4,0,8,2] [] Required := by
  refine priced 10002 [(682,p 0x1931492a520e4c83143988),(227,p 0x1931492a520e4473143188),(227,p 0x193149264a0e4473143188),(228,p 0xc98a493250722398a)] ?_
  decide +kernel

theorem step218709 : Forces 13 101 12 [1,5,9,0,7,11,3,0,4,0,8,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step218710 : Forces 13 101 12 [1,5,9,0,7,0,3,11,4,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step218711 : Forces 13 101 12 [1,5,9,0,7,0,3,0,4,11,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step141077 : Forces 13 101 11 [1,5,9,0,7,0,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step218707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step218708⟩, True.intro⟩, step218709⟩, True.intro⟩, step218710⟩, True.intro⟩, step218711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80395 : Forces 13 101 10 [1,5,9,0,7,0,3,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141077
  decide +kernel

theorem step218712 : Forces 13 101 12 [1,5,0,9,7,0,3,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218713 : Forces 13 101 12 [1,5,11,9,7,0,3,0,4,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step311845 : Forces 13 101 13 [1,5,0,9,7,11,3,0,4,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step311846 : Forces 13 101 13 [1,5,12,9,7,11,3,0,4,0,8,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step311847 : Forces 13 101 13 [1,5,0,9,7,11,3,12,4,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step311848 : Forces 13 101 13 [1,5,0,9,7,11,3,0,4,12,8,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step218714 : Forces 13 101 12 [1,5,0,9,7,11,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step311845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311847⟩, True.intro⟩, step311848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218715 : Forces 13 101 12 [1,5,0,9,7,0,3,11,4,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step311849 : Forces 13 101 13 [1,5,0,9,7,0,3,0,4,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311850 : Forces 13 101 13 [1,5,12,9,7,0,3,0,4,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step311851 : Forces 13 101 13 [1,5,0,9,7,12,3,0,4,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step311852 : Forces 13 101 13 [1,5,0,9,7,0,3,12,4,11,8,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step218716 : Forces 13 101 12 [1,5,0,9,7,0,3,0,4,11,8,2] [] Required := by
  refine splitGap ?_ step311849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311850⟩, True.intro⟩, True.intro⟩, step311851⟩, True.intro⟩, step311852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141078 : Forces 13 101 11 [1,5,0,9,7,0,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step218712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218713⟩, True.intro⟩, True.intro⟩, step218714⟩, True.intro⟩, step218715⟩, True.intro⟩, step218716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80396 : Forces 13 101 10 [1,5,0,9,7,0,3,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141078
  decide +kernel

theorem step218717 : Forces 13 101 12 [1,5,0,0,7,9,3,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step218718 : Forces 13 101 12 [1,5,11,0,7,9,3,0,4,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step383011 : Forces 13 101 14 [1,5,0,11,7,9,3,0,4,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step383012 : Forces 13 101 14 [1,5,13,11,7,9,3,0,4,0,8,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step383013 : Forces 13 101 14 [1,5,0,11,7,9,3,13,4,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step383014 : Forces 13 101 14 [1,5,0,11,7,9,3,0,4,13,8,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step311853 : Forces 13 101 13 [1,5,0,11,7,9,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step383011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383013⟩, True.intro⟩, step383014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218719 : Forces 13 101 12 [1,5,0,11,7,9,3,0,4,0,8,2] [] Required := by
  refine advance 5 7 ?_ step311853
  decide +kernel

theorem step218720 : Forces 13 101 12 [1,5,0,0,7,9,3,11,4,0,8,2] [] Required := by
  refine priced 10008 [(455,p 0xc98a48c520628e314614a2933c718838c2),(909,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step218721 : Forces 13 101 12 [1,5,0,0,7,9,3,0,4,11,8,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step141079 : Forces 13 101 11 [1,5,0,0,7,9,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step218717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218718⟩, step218719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218720⟩, True.intro⟩, step218721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80397 : Forces 13 101 10 [1,5,0,0,7,9,3,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step141079
  decide +kernel

theorem step80398 : Forces 13 101 10 [1,5,0,0,7,0,3,9,4,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step80399 : Forces 13 101 10 [1,5,0,0,7,0,3,0,4,9,8,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step38340 : Forces 13 101 9 [1,5,0,0,7,0,3,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step80394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80395⟩, step80396⟩, True.intro⟩, step80397⟩, True.intro⟩, step80398⟩, True.intro⟩, step80399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17200 : Forces 13 101 8 [1,5,0,0,7,0,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step38334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38335⟩, step38336⟩, True.intro⟩, step38337⟩, True.intro⟩, step38338⟩, True.intro⟩, step38339⟩, step38340⟩, True.intro⟩
  decide +kernel

theorem step38341 : Forces 13 101 9 [1,5,0,0,0,7,3,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step80400 : Forces 13 101 10 [1,5,8,0,0,7,3,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step80401 : Forces 13 101 10 [1,5,8,9,0,7,3,0,4,0,0,2] [] Required := by
  refine priced 10002 [(476,p 0xcb262924c941c4a0c3c72902946),(953,p 0x6593149264a0e21061e3148),(476,p 0x6572949264a0e21061e2948)] ?_
  decide +kernel

theorem step80402 : Forces 13 101 10 [1,5,8,0,9,7,3,0,4,0,0,2] [] Required := by
  refine priced 9997 [(526,p 0x32c98a499310714830941478e41872083902),(263,p 0xcaa52924c841c2108),(1316,p 0x32a94a4884202108),(1579,p 0x5ad6)] ?_
  decide +kernel

theorem step80403 : Forces 13 101 10 [1,5,8,0,0,7,3,9,4,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step80404 : Forces 13 101 10 [1,5,8,0,0,7,3,0,4,9,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step311854 : Forces 13 101 13 [1,5,8,0,0,7,3,0,4,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step311855 : Forces 13 101 13 [1,5,8,12,0,7,3,0,4,0,9,2] [] Required := by
  refine priced 10000 [(870,p 0x3262924c941c4a0c3c72902946),(434,p 0x193149264a0e25061e3148),(435,p 0x192d49264a0e21061e2948)] ?_
  decide +kernel

theorem step439936 : Forces 13 101 16 [1,5,8,0,12,7,3,0,4,0,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step447471 : Forces 13 101 17 [1,5,8,15,12,7,3,0,4,0,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step447472 : Forces 13 101 17 [1,5,8,15,12,7,3,16,4,0,9,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step447473 : Forces 13 101 17 [1,5,8,15,12,7,3,0,4,16,9,2] [] Required := by
  refine collision 3 5 9 12 27 ?_
  decide +kernel

theorem step439937 : Forces 13 101 16 [1,5,8,15,12,7,3,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step447471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447472⟩, True.intro⟩, step447473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439938 : Forces 13 101 16 [1,5,8,0,12,7,3,15,4,0,9,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step439939 : Forces 13 101 16 [1,5,8,0,12,7,3,0,4,15,9,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step421527 : Forces 13 101 15 [1,5,8,0,12,7,3,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step439936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439938⟩, True.intro⟩, step439939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383015 : Forces 13 101 14 [1,5,8,0,12,7,3,0,4,0,9,2] [] Required := by
  refine advance 0 3 ?_ step421527
  decide +kernel

theorem step311856 : Forces 13 101 13 [1,5,8,0,12,7,3,0,4,0,9,2] [] Required := by
  refine advance 1 3 ?_ step383015
  decide +kernel

theorem step311857 : Forces 13 101 13 [1,5,8,0,0,7,3,12,4,0,9,2] [] Required := by
  refine priced 33 [(6,p 0x1929491e58841842082102),(2,p 0x1929491e2108),(1,p 0x294a1e2108)] ?_
  decide +kernel

theorem step311858 : Forces 13 101 13 [1,5,8,0,0,7,3,0,4,12,9,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e58841842082102)] ?_
  decide +kernel

theorem step218722 : Forces 13 101 12 [1,5,8,0,0,7,3,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step311854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step311855⟩, step311856⟩, True.intro⟩, True.intro⟩, step311857⟩, True.intro⟩, step311858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141080 : Forces 13 101 11 [1,5,8,0,0,7,3,0,4,0,9,2] [] Required := by
  refine advance 10 12 ?_ step218722
  decide +kernel

theorem step80405 : Forces 13 101 10 [1,5,8,0,0,7,3,0,4,0,9,2] [] Required := by
  refine advance 5 7 ?_ step141080
  decide +kernel

theorem step38342 : Forces 13 101 9 [1,5,8,0,0,7,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step80400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step80401⟩, step80402⟩, True.intro⟩, True.intro⟩, step80403⟩, True.intro⟩, step80404⟩, step80405⟩, True.intro⟩
  decide +kernel

theorem step38343 : Forces 13 101 9 [1,5,0,8,0,7,3,0,4,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step80406 : Forces 13 101 10 [1,5,0,0,8,7,3,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step80407 : Forces 13 101 10 [1,5,9,0,8,7,3,0,4,0,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80408 : Forces 13 101 10 [1,5,0,9,8,7,3,0,4,0,0,2] [] Required := by
  refine priced 51 [(2,p 0x32c98a499310714830a4144a083c718838c2),(3,p 0xcb262924c941c420c2c418820c2)] ?_
  decide +kernel

theorem step80409 : Forces 13 101 10 [1,5,0,0,8,7,3,9,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step218723 : Forces 13 101 12 [1,5,0,0,8,7,3,0,4,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step218724 : Forces 13 101 12 [1,5,11,0,8,7,3,0,4,9,0,2] [] Required := by
  refine priced 10007 [(455,p 0x19316a18b499310714830a41478e41872083902),(2727,p 0x18b5884202108)] ?_
  decide +kernel

theorem step218725 : Forces 13 101 12 [1,5,0,11,8,7,3,0,4,9,0,2] [] Required := by
  refine priced 10007 [(159,p 0x19316a18b499310718830c41452083c718838c2),(1270,p 0x64c5a862d24c941c420c24418820c2)] ?_
  decide +kernel

theorem step218726 : Forces 13 101 12 [1,5,0,0,8,7,3,11,4,9,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step218727 : Forces 13 101 12 [1,5,0,0,8,7,3,0,4,9,11,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step141081 : Forces 13 101 11 [1,5,0,0,8,7,3,0,4,9,0,2] [] Required := by
  refine splitGap ?_ step218723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218724⟩, step218725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218726⟩, True.intro⟩, True.intro⟩, step218727⟩, True.intro⟩
  decide +kernel

theorem step80410 : Forces 13 101 10 [1,5,0,0,8,7,3,0,4,9,0,2] [] Required := by
  refine advance 5 7 ?_ step141081
  decide +kernel

theorem step311859 : Forces 13 101 13 [1,5,0,0,8,7,3,0,4,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step311860 : Forces 13 101 13 [1,5,12,0,8,7,3,0,4,0,9,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step311861 : Forces 13 101 13 [1,5,0,12,8,7,3,0,4,0,9,2] [] Required := by
  refine priced 10007 [(233,p 0xc98a499310716830a4144a083c718838c2),(930,p 0x3262924c941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step311862 : Forces 13 101 13 [1,5,0,0,8,7,3,12,4,0,9,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step383016 : Forces 13 101 14 [1,5,0,0,8,7,3,0,4,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step383017 : Forces 13 101 14 [1,5,13,0,8,7,3,0,4,12,9,2] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step383018 : Forces 13 101 14 [1,5,0,13,8,7,3,0,4,12,9,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step383019 : Forces 13 101 14 [1,5,0,0,8,7,3,13,4,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step311863 : Forces 13 101 13 [1,5,0,0,8,7,3,0,4,12,9,2] [] Required := by
  refine splitGap ?_ step383016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383017⟩, step383018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218728 : Forces 13 101 12 [1,5,0,0,8,7,3,0,4,0,9,2] [] Required := by
  refine splitGap ?_ step311859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311860⟩, step311861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311862⟩, True.intro⟩, step311863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141082 : Forces 13 101 11 [1,5,0,0,8,7,3,0,4,0,9,2] [] Required := by
  refine advance 10 12 ?_ step218728
  decide +kernel

theorem step80411 : Forces 13 101 10 [1,5,0,0,8,7,3,0,4,0,9,2] [] Required := by
  refine advance 5 7 ?_ step141082
  decide +kernel

theorem step38344 : Forces 13 101 9 [1,5,0,0,8,7,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step80406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80407⟩, step80408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80409⟩, True.intro⟩, step80410⟩, step80411⟩, True.intro⟩
  decide +kernel

theorem step38345 : Forces 13 101 9 [1,5,0,0,0,7,3,8,4,0,0,2] [] Required := by
  refine priced 9997 [(119,p 0x659314918a40c51c628c55344818840c2),(238,p 0x32c96a48a520528e44f24418820c2),(833,p 0x32c94a48a520528e44b24418820c2),(1429,p 0x64a52859218c6)] ?_
  decide +kernel

theorem step38346 : Forces 13 101 9 [1,5,0,0,0,7,3,0,4,8,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d254a41c4a0c3cf2c418820c2),(1,p 0x18b58529418c6)] ?_
  decide +kernel

theorem step38347 : Forces 13 101 9 [1,5,0,0,0,7,3,0,4,0,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step17201 : Forces 13 101 8 [1,5,0,0,0,7,3,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step38341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38342⟩, step38343⟩, step38344⟩, True.intro⟩, True.intro⟩, step38345⟩, True.intro⟩, step38346⟩, step38347⟩, True.intro⟩
  decide +kernel

theorem step17202 : Forces 13 101 8 [1,5,0,0,0,0,3,7,4,0,0,2] [] Required := by
  refine priced 73 [(3,p 0xcb26292314818a3934d12c518828c2),(3,p 0xcb26292314816a39344f2c518828c2),(1,p 0xc94a5112cb24318818c2),(2,p 0xc94a5112c91c318818c2),(1,p 0xc94a50f2c91c318818c2),(2,p 0x18b58d2c91c318818c2),(2,p 0xc5ac2108)] ?_
  decide +kernel

theorem step17203 : Forces 13 101 8 [1,5,0,0,0,0,3,0,4,7,0,2] [] Required := by
  refine priced 10002 [(208,p 0xc98b50c5a4a9483933cf2c418820c2),(625,p 0xc98b50c5a4a9483913cf2c418820c2),(209,p 0xc98b50c5a4a9483913cd2c418820c2),(625,p 0xc98b50c5a4992838f3cb24318818c2),(208,p 0x34529418c6)] ?_
  decide +kernel

end Pure13L101
