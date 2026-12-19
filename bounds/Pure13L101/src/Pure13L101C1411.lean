import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39894 : Forces 13 101 9 [1,4,0,6,7,0,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831439882c518828c2),(1,p 0xcb262924d3447314318824418820c2),(1,p 0x19314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step39895 : Forces 13 101 9 [1,4,8,6,7,0,0,0,3,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step83112 : Forces 13 101 10 [1,4,0,6,7,8,0,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step83113 : Forces 13 101 10 [1,4,9,6,7,8,0,0,3,0,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step83114 : Forces 13 101 10 [1,4,0,6,7,8,9,0,3,0,0,2] [] Required := by
  refine priced 41 [(1,p 0x32c98a49931071483094144a083c618830c2),(4,p 0xcb2629254941c420c2c418820c2)] ?_
  decide +kernel

theorem step83115 : Forces 13 101 10 [1,4,0,6,7,8,0,9,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step83116 : Forces 13 101 10 [1,4,0,6,7,8,0,0,3,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d4316932a92730739439c834518828c2),(1,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step143960 : Forces 13 101 11 [1,4,0,6,7,8,0,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step143961 : Forces 13 101 11 [1,4,10,6,7,8,0,0,3,0,9,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step315207 : Forces 13 101 13 [1,4,0,6,7,8,10,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315208 : Forces 13 101 13 [1,4,12,6,7,8,10,0,3,0,9,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step315209 : Forces 13 101 13 [1,4,0,6,7,8,10,12,3,0,9,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step315210 : Forces 13 101 13 [1,4,0,6,7,8,10,0,3,12,9,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step222012 : Forces 13 101 12 [1,4,0,6,7,8,10,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315209⟩, True.intro⟩, step315210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143962 : Forces 13 101 11 [1,4,0,6,7,8,10,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222012
  decide +kernel

theorem step143963 : Forces 13 101 11 [1,4,0,6,7,8,0,10,3,0,9,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step143964 : Forces 13 101 11 [1,4,0,6,7,8,0,0,3,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step83117 : Forces 13 101 10 [1,4,0,6,7,8,0,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step143960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143962⟩, step143963⟩, True.intro⟩, step143964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39896 : Forces 13 101 9 [1,4,0,6,7,8,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83114⟩, step83115⟩, True.intro⟩, step83116⟩, step83117⟩, True.intro⟩
  decide +kernel

theorem step83118 : Forces 13 101 10 [1,4,0,6,7,0,8,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step83119 : Forces 13 101 10 [1,4,9,6,7,0,8,0,3,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step83120 : Forces 13 101 10 [1,4,0,6,7,9,8,0,3,0,0,2] [] Required := by
  refine priced 41 [(1,p 0x32c98a49931071483094144a083c618830c2),(4,p 0xcb2629254941c420c2c418820c2)] ?_
  decide +kernel

theorem step83121 : Forces 13 101 10 [1,4,0,6,7,0,8,9,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step83122 : Forces 13 101 10 [1,4,0,6,7,0,8,0,3,9,0,2] [] Required := by
  refine priced 50 [(4,p 0x3262d4316932520e4c731439882c518828c2),(2,p 0x3262d431692a4a0e3c731439882c418820c2),(3,p 0xc5ac318c)] ?_
  decide +kernel

theorem step143965 : Forces 13 101 11 [1,4,0,6,7,0,8,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step143966 : Forces 13 101 11 [1,4,10,6,7,0,8,0,3,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step315211 : Forces 13 101 13 [1,4,0,6,7,10,8,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315212 : Forces 13 101 13 [1,4,12,6,7,10,8,0,3,0,9,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step315213 : Forces 13 101 13 [1,4,0,6,7,10,8,12,3,0,9,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step315214 : Forces 13 101 13 [1,4,0,6,7,10,8,0,3,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step222013 : Forces 13 101 12 [1,4,0,6,7,10,8,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315212⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315213⟩, True.intro⟩, step315214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143967 : Forces 13 101 11 [1,4,0,6,7,10,8,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222013
  decide +kernel

theorem step143968 : Forces 13 101 11 [1,4,0,6,7,0,8,10,3,0,9,2] [] Required := by
  refine collision 3 5 7 9 13 ?_
  decide +kernel

theorem step143969 : Forces 13 101 11 [1,4,0,6,7,0,8,0,3,10,9,2] [] Required := by
  refine collision 3 5 8 10 13 ?_
  decide +kernel

theorem step83123 : Forces 13 101 10 [1,4,0,6,7,0,8,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step143965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143966⟩, True.intro⟩, True.intro⟩, step143967⟩, True.intro⟩, step143968⟩, True.intro⟩, step143969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39897 : Forces 13 101 9 [1,4,0,6,7,0,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83119⟩, True.intro⟩, True.intro⟩, step83120⟩, True.intro⟩, step83121⟩, True.intro⟩, step83122⟩, step83123⟩, True.intro⟩
  decide +kernel

theorem step39898 : Forces 13 101 9 [1,4,0,6,7,0,0,8,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step39899 : Forces 13 101 9 [1,4,0,6,7,0,0,0,3,8,0,2] [] Required := by
  refine priced 10000 [(370,p 0x64c5a862d26554c831439882c518828c2),(556,p 0x64c5a862d265544731439882c518828c2),(185,p 0x64c5a862d25533c731439882c518828c2),(741,p 0x316b1e318c)] ?_
  decide +kernel

theorem step83124 : Forces 13 101 10 [1,4,0,6,7,0,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step83125 : Forces 13 101 10 [1,4,9,6,7,0,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step222014 : Forces 13 101 12 [1,4,0,6,7,9,0,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222015 : Forces 13 101 12 [1,4,11,6,7,9,0,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step315215 : Forces 13 101 13 [1,4,0,6,7,9,11,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315216 : Forces 13 101 13 [1,4,12,6,7,9,11,0,3,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step315217 : Forces 13 101 13 [1,4,0,6,7,9,11,12,3,0,8,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step315218 : Forces 13 101 13 [1,4,0,6,7,9,11,0,3,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step222016 : Forces 13 101 12 [1,4,0,6,7,9,11,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315217⟩, True.intro⟩, step315218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222017 : Forces 13 101 12 [1,4,0,6,7,9,0,11,3,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step222018 : Forces 13 101 12 [1,4,0,6,7,9,0,0,3,11,8,2] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step143970 : Forces 13 101 11 [1,4,0,6,7,9,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222016⟩, step222017⟩, True.intro⟩, step222018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83126 : Forces 13 101 10 [1,4,0,6,7,9,0,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step143970
  decide +kernel

theorem step222019 : Forces 13 101 12 [1,4,0,6,7,0,9,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step222020 : Forces 13 101 12 [1,4,11,6,7,0,9,0,3,0,8,2] [] Required := by
  refine priced 9997 [(235,p 0x32629264c41c99262883103986),(118,p 0x32629264c41c99062873103186),(823,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step315219 : Forces 13 101 13 [1,4,0,6,7,11,9,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315220 : Forces 13 101 13 [1,4,12,6,7,11,9,0,3,0,8,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step315221 : Forces 13 101 13 [1,4,0,6,7,11,9,12,3,0,8,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step315222 : Forces 13 101 13 [1,4,0,6,7,11,9,0,3,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step222021 : Forces 13 101 12 [1,4,0,6,7,11,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315221⟩, True.intro⟩, step315222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222022 : Forces 13 101 12 [1,4,0,6,7,0,9,11,3,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c8314398834518828c2)] ?_
  decide +kernel

theorem step315223 : Forces 13 101 13 [1,4,0,6,7,0,9,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step315224 : Forces 13 101 13 [1,4,12,6,7,0,9,0,3,11,8,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step315225 : Forces 13 101 13 [1,4,0,6,7,12,9,0,3,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step315226 : Forces 13 101 13 [1,4,0,6,7,0,9,12,3,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step222023 : Forces 13 101 12 [1,4,0,6,7,0,9,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step315223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315224⟩, True.intro⟩, True.intro⟩, step315225⟩, True.intro⟩, step315226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143971 : Forces 13 101 11 [1,4,0,6,7,0,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222020⟩, True.intro⟩, True.intro⟩, step222021⟩, True.intro⟩, step222022⟩, True.intro⟩, step222023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83127 : Forces 13 101 10 [1,4,0,6,7,0,9,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step143971
  decide +kernel

theorem step83128 : Forces 13 101 10 [1,4,0,6,7,0,0,9,3,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step83129 : Forces 13 101 10 [1,4,0,6,7,0,0,0,3,9,8,2] [] Required := by
  refine priced 10 [(1,p 0x6554c7314398834518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step39900 : Forces 13 101 9 [1,4,0,6,7,0,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83125⟩, True.intro⟩, True.intro⟩, step83126⟩, step83127⟩, step83128⟩, True.intro⟩, step83129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17998 : Forces 13 101 8 [1,4,0,6,7,0,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step39894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39895⟩, True.intro⟩, True.intro⟩, step39896⟩, step39897⟩, step39898⟩, True.intro⟩, step39899⟩, step39900⟩, True.intro⟩
  decide +kernel

theorem step39901 : Forces 13 101 9 [1,4,0,6,0,7,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step39902 : Forces 13 101 9 [1,4,8,6,0,7,0,0,3,0,0,2] [] Required := by
  refine priced 10001 [(930,p 0x65931492a992730f18a40c51852882942),(233,p 0xcb262925511ce61a2948),(697,p 0x32a94a493447398294a),(233,p 0x32a94a4933c7398294a)] ?_
  decide +kernel

theorem step83130 : Forces 13 101 10 [1,4,0,6,8,7,0,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step83131 : Forces 13 101 10 [1,4,9,6,8,7,0,0,3,0,0,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step83132 : Forces 13 101 10 [1,4,0,6,8,7,9,0,3,0,0,2] [] Required := by
  refine priced 41 [(1,p 0x32c98a49931071483094144a083c618830c2),(4,p 0xcb2629254941c420c2c418820c2)] ?_
  decide +kernel

theorem step83133 : Forces 13 101 10 [1,4,0,6,8,7,0,9,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step143972 : Forces 13 101 11 [1,4,0,6,8,7,0,0,3,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step143973 : Forces 13 101 11 [1,4,10,6,8,7,0,0,3,9,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step143974 : Forces 13 101 11 [1,4,0,6,8,7,10,0,3,9,0,2] [] Required := by
  refine priced 17 [(1,p 0xc98b50c5a4c948389418420a34518828c2),(1,p 0x64c5a862d254941c420c2c418820c2)] ?_
  decide +kernel

theorem step143975 : Forces 13 101 11 [1,4,0,6,8,7,0,10,3,9,0,2] [] Required := by
  refine priced 10001 [(143,p 0x19316a18b48c5a0c94730a39441c834518828c2),(857,p 0xc98b50c5a462d054939841ca34518828c2)] ?_
  decide +kernel

theorem step143976 : Forces 13 101 11 [1,4,0,6,8,7,0,0,3,9,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step83134 : Forces 13 101 10 [1,4,0,6,8,7,0,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step143972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143974⟩, step143975⟩, True.intro⟩, True.intro⟩, step143976⟩, True.intro⟩
  decide +kernel

theorem step143977 : Forces 13 101 11 [1,4,0,6,8,7,0,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step143978 : Forces 13 101 11 [1,4,10,6,8,7,0,0,3,0,9,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step315227 : Forces 13 101 13 [1,4,0,6,8,7,10,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315228 : Forces 13 101 13 [1,4,12,6,8,7,10,0,3,0,9,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step315229 : Forces 13 101 13 [1,4,0,6,8,7,10,12,3,0,9,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step315230 : Forces 13 101 13 [1,4,0,6,8,7,10,0,3,12,9,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step222024 : Forces 13 101 12 [1,4,0,6,8,7,10,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315229⟩, True.intro⟩, step315230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143979 : Forces 13 101 11 [1,4,0,6,8,7,10,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222024
  decide +kernel

theorem step143980 : Forces 13 101 11 [1,4,0,6,8,7,0,10,3,0,9,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c834518828c2),(527,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step143981 : Forces 13 101 11 [1,4,0,6,8,7,0,0,3,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step83135 : Forces 13 101 10 [1,4,0,6,8,7,0,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step143977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143979⟩, step143980⟩, True.intro⟩, step143981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39903 : Forces 13 101 9 [1,4,0,6,8,7,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83132⟩, step83133⟩, True.intro⟩, step83134⟩, step83135⟩, True.intro⟩
  decide +kernel

theorem step39904 : Forces 13 101 9 [1,4,0,6,0,7,8,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step83136 : Forces 13 101 10 [1,4,0,6,0,7,0,8,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step83137 : Forces 13 101 10 [1,4,9,6,0,7,0,8,3,0,0,2] [] Required := by
  refine priced 5 [(1,p 0xcb2529229482641cc3462902946)] ?_
  decide +kernel

theorem step83138 : Forces 13 101 10 [1,4,0,6,9,7,0,8,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step83139 : Forces 13 101 10 [1,4,0,6,0,7,9,8,3,0,0,2] [] Required := by
  refine priced 10001 [(357,p 0x32c98a48c520628e294626494834618830c2),(143,p 0x1964c524629029472239482c418820c2),(786,p 0xcb2529229481a314824418820c2),(1071,p 0x62d6)] ?_
  decide +kernel

theorem step83140 : Forces 13 101 10 [1,4,0,6,0,7,0,8,3,9,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step83141 : Forces 13 101 10 [1,4,0,6,0,7,0,8,3,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step39905 : Forces 13 101 9 [1,4,0,6,0,7,0,8,3,0,0,2] [] Required := by
  refine splitGap ?_ step83136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83137⟩, True.intro⟩, step83138⟩, True.intro⟩, step83139⟩, True.intro⟩, True.intro⟩, step83140⟩, step83141⟩, True.intro⟩
  decide +kernel

theorem step39906 : Forces 13 101 9 [1,4,0,6,0,7,0,0,3,8,0,2] [] Required := by
  refine priced 10002 [(556,p 0x64c5a862d265524e61e39482c518828c2),(277,p 0x64c5a862d255320e61e394824418820c2),(556,p 0x64c5a862d25531ce61e314824418820c2),(278,p 0x18b58739c294a)] ?_
  decide +kernel

theorem step83142 : Forces 13 101 10 [1,4,0,6,0,7,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step83143 : Forces 13 101 10 [1,4,9,6,0,7,0,0,3,0,8,2] [] Required := by
  refine priced 10001 [(566,p 0x1931492a992730f18a40c51852882942),(377,p 0x64c524aa641cc3c62902946),(378,p 0x3262924d31ce61a3148),(1132,p 0x14a5133c7398294a)] ?_
  decide +kernel

theorem step222025 : Forces 13 101 12 [1,4,0,6,9,7,0,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222026 : Forces 13 101 12 [1,4,11,6,9,7,0,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step315231 : Forces 13 101 13 [1,4,0,6,9,7,11,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315232 : Forces 13 101 13 [1,4,12,6,9,7,11,0,3,0,8,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step315233 : Forces 13 101 13 [1,4,0,6,9,7,11,12,3,0,8,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step315234 : Forces 13 101 13 [1,4,0,6,9,7,11,0,3,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step222027 : Forces 13 101 12 [1,4,0,6,9,7,11,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315233⟩, True.intro⟩, step315234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315235 : Forces 13 101 13 [1,4,0,6,9,7,0,11,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315236 : Forces 13 101 13 [1,4,12,6,9,7,0,11,3,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step315237 : Forces 13 101 13 [1,4,0,6,9,7,12,11,3,0,8,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step315238 : Forces 13 101 13 [1,4,0,6,9,7,0,11,3,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step222028 : Forces 13 101 12 [1,4,0,6,9,7,0,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step315235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315237⟩, True.intro⟩, True.intro⟩, step315238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222029 : Forces 13 101 12 [1,4,0,6,9,7,0,0,3,11,8,2] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step143982 : Forces 13 101 11 [1,4,0,6,9,7,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222027⟩, step222028⟩, True.intro⟩, step222029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83144 : Forces 13 101 10 [1,4,0,6,9,7,0,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step143982
  decide +kernel

theorem step222030 : Forces 13 101 12 [1,4,0,6,0,7,9,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step222031 : Forces 13 101 12 [1,4,11,6,0,7,9,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step315239 : Forces 13 101 13 [1,4,0,6,11,7,9,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315240 : Forces 13 101 13 [1,4,12,6,11,7,9,0,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315241 : Forces 13 101 13 [1,4,0,6,11,7,9,12,3,0,8,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step385489 : Forces 13 101 14 [1,4,0,6,11,7,9,0,3,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step385490 : Forces 13 101 14 [1,4,13,6,11,7,9,0,3,12,8,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step385491 : Forces 13 101 14 [1,4,0,6,11,7,9,13,3,12,8,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step315242 : Forces 13 101 13 [1,4,0,6,11,7,9,0,3,12,8,2] [] Required := by
  refine splitGap ?_ step385489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222032 : Forces 13 101 12 [1,4,0,6,11,7,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315241⟩, True.intro⟩, step315242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315243 : Forces 13 101 13 [1,4,0,6,0,7,9,11,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315244 : Forces 13 101 13 [1,4,12,6,0,7,9,11,3,0,8,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step315245 : Forces 13 101 13 [1,4,0,6,12,7,9,11,3,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step315246 : Forces 13 101 13 [1,4,0,6,0,7,9,11,3,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step222033 : Forces 13 101 12 [1,4,0,6,0,7,9,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step315243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315244⟩, True.intro⟩, step315245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315247 : Forces 13 101 13 [1,4,0,6,0,7,9,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step315248 : Forces 13 101 13 [1,4,12,6,0,7,9,0,3,11,8,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step315249 : Forces 13 101 13 [1,4,0,6,12,7,9,0,3,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step315250 : Forces 13 101 13 [1,4,0,6,0,7,9,12,3,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step222034 : Forces 13 101 12 [1,4,0,6,0,7,9,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step315247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315248⟩, True.intro⟩, step315249⟩, True.intro⟩, True.intro⟩, step315250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143983 : Forces 13 101 11 [1,4,0,6,0,7,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222031⟩, True.intro⟩, step222032⟩, True.intro⟩, True.intro⟩, step222033⟩, True.intro⟩, step222034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83145 : Forces 13 101 10 [1,4,0,6,0,7,9,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step143983
  decide +kernel

theorem step222035 : Forces 13 101 12 [1,4,0,6,0,7,0,9,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step385492 : Forces 13 101 14 [1,4,11,6,0,7,0,9,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step385493 : Forces 13 101 14 [1,4,11,6,13,7,0,9,3,0,8,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step385494 : Forces 13 101 14 [1,4,11,6,0,7,13,9,3,0,8,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step385495 : Forces 13 101 14 [1,4,11,6,0,7,0,9,3,13,8,2] [] Required := by
  refine collision 1 4 9 11 21 ?_
  decide +kernel

theorem step315251 : Forces 13 101 13 [1,4,11,6,0,7,0,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step385492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385493⟩, True.intro⟩, step385494⟩, True.intro⟩, True.intro⟩, step385495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222036 : Forces 13 101 12 [1,4,11,6,0,7,0,9,3,0,8,2] [] Required := by
  refine advance 7 9 ?_ step315251
  decide +kernel

theorem step385496 : Forces 13 101 14 [1,4,0,6,11,7,0,9,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385497 : Forces 13 101 14 [1,4,13,6,11,7,0,9,3,0,8,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step385498 : Forces 13 101 14 [1,4,0,6,11,7,13,9,3,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step385499 : Forces 13 101 14 [1,4,0,6,11,7,0,9,3,13,8,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step315252 : Forces 13 101 13 [1,4,0,6,11,7,0,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step385496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385498⟩, True.intro⟩, True.intro⟩, step385499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222037 : Forces 13 101 12 [1,4,0,6,11,7,0,9,3,0,8,2] [] Required := by
  refine advance 7 9 ?_ step315252
  decide +kernel

theorem step385500 : Forces 13 101 14 [1,4,0,6,0,7,11,9,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385501 : Forces 13 101 14 [1,4,13,6,0,7,11,9,3,0,8,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step385502 : Forces 13 101 14 [1,4,0,6,13,7,11,9,3,0,8,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step385503 : Forces 13 101 14 [1,4,0,6,0,7,11,9,3,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step315253 : Forces 13 101 13 [1,4,0,6,0,7,11,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step385500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385501⟩, True.intro⟩, step385502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222038 : Forces 13 101 12 [1,4,0,6,0,7,11,9,3,0,8,2] [] Required := by
  refine advance 7 9 ?_ step315253
  decide +kernel

theorem step222039 : Forces 13 101 12 [1,4,0,6,0,7,0,9,3,11,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step143984 : Forces 13 101 11 [1,4,0,6,0,7,0,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step222035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222036⟩, True.intro⟩, step222037⟩, True.intro⟩, step222038⟩, True.intro⟩, True.intro⟩, step222039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83146 : Forces 13 101 10 [1,4,0,6,0,7,0,9,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step143984
  decide +kernel

theorem step83147 : Forces 13 101 10 [1,4,0,6,0,7,0,0,3,9,8,2] [] Required := by
  refine priced 25 [(1,p 0x65524e61e39482c418820c2),(3,p 0x5531ce61e314824418820c2),(1,p 0x739c294a),(2,p 0x294a)] ?_
  decide +kernel

theorem step39907 : Forces 13 101 9 [1,4,0,6,0,7,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83143⟩, True.intro⟩, step83144⟩, True.intro⟩, step83145⟩, step83146⟩, True.intro⟩, step83147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17999 : Forces 13 101 8 [1,4,0,6,0,7,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step39901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39902⟩, True.intro⟩, step39903⟩, True.intro⟩, step39904⟩, step39905⟩, True.intro⟩, step39906⟩, step39907⟩, True.intro⟩
  decide +kernel

theorem step39908 : Forces 13 101 9 [1,4,0,6,0,0,7,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step39909 : Forces 13 101 9 [1,4,8,6,0,0,7,0,3,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x65931492a4a0e4cf18a40a51852882942),(715,p 0xcb262924c941c89e3148),(357,p 0xcaa52924c941c7962948)] ?_
  decide +kernel

theorem step83148 : Forces 13 101 10 [1,4,0,6,8,0,7,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step83149 : Forces 13 101 10 [1,4,9,6,8,0,7,0,3,0,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step83150 : Forces 13 101 10 [1,4,0,6,8,9,7,0,3,0,0,2] [] Required := by
  refine priced 41 [(1,p 0x32c98a49931071483094144a083c618830c2),(4,p 0xcb2629254941c420c2c418820c2)] ?_
  decide +kernel

theorem step83151 : Forces 13 101 10 [1,4,0,6,8,0,7,9,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step83152 : Forces 13 101 10 [1,4,0,6,8,0,7,0,3,9,0,2] [] Required := by
  refine priced 50 [(4,p 0x3262d4316932520e4c731439882c518828c2),(2,p 0x3262d431692a4a0e3c731439882c418820c2),(3,p 0xc5ac318c)] ?_
  decide +kernel

theorem step143985 : Forces 13 101 11 [1,4,0,6,8,0,7,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step143986 : Forces 13 101 11 [1,4,10,6,8,0,7,0,3,0,9,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step315254 : Forces 13 101 13 [1,4,0,6,8,10,7,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315255 : Forces 13 101 13 [1,4,12,6,8,10,7,0,3,0,9,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step315256 : Forces 13 101 13 [1,4,0,6,8,10,7,12,3,0,9,2] [] Required := by
  refine priced 49 [(4,p 0xc98a48c520528e34518828c2),(1,p 0x64a52452902c518828c2)] ?_
  decide +kernel

theorem step315257 : Forces 13 101 13 [1,4,0,6,8,10,7,0,3,12,9,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step222040 : Forces 13 101 12 [1,4,0,6,8,10,7,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315256⟩, True.intro⟩, step315257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143987 : Forces 13 101 11 [1,4,0,6,8,10,7,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222040
  decide +kernel

theorem step143988 : Forces 13 101 11 [1,4,0,6,8,0,7,10,3,0,9,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520528e4c9314398834518828c2),(527,p 0x64c52462904c831431882c518828c2)] ?_
  decide +kernel

theorem step143989 : Forces 13 101 11 [1,4,0,6,8,0,7,0,3,10,9,2] [] Required := by
  refine priced 25 [(2,p 0x32520e4c731439882c518828c2),(1,p 0x2a4a0e3c731439882c418820c2),(3,p 0x318c)] ?_
  decide +kernel

theorem step83153 : Forces 13 101 10 [1,4,0,6,8,0,7,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step143985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143986⟩, True.intro⟩, True.intro⟩, step143987⟩, True.intro⟩, step143988⟩, True.intro⟩, step143989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39910 : Forces 13 101 9 [1,4,0,6,8,0,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83149⟩, True.intro⟩, True.intro⟩, step83150⟩, True.intro⟩, step83151⟩, True.intro⟩, step83152⟩, step83153⟩, True.intro⟩
  decide +kernel

theorem step39911 : Forces 13 101 9 [1,4,0,6,0,8,7,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step39912 : Forces 13 101 9 [1,4,0,6,0,0,7,8,3,0,0,2] [] Required := by
  refine priced 9997 [(816,p 0x659314918a40a51c9a239482c518828c2),(204,p 0x32c98a48a52099e31482c418820c2),(204,p 0x1954a52489a294824418820c2),(409,p 0xc5ac318c)] ?_
  decide +kernel

theorem step39913 : Forces 13 101 9 [1,4,0,6,0,0,7,0,3,8,0,2] [] Required := by
  refine priced 10000 [(234,p 0x64c5a862d264a41c99e39482c518828c2),(235,p 0x64c5a862d264a41c99e39482c418820c2),(625,p 0x64c5a862d254941c89e39482c418820c2),(312,p 0x64c5a862d254941c79e314824418820c2),(313,p 0x316b1a294a)] ?_
  decide +kernel

theorem step83154 : Forces 13 101 10 [1,4,0,6,0,0,7,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step83155 : Forces 13 101 10 [1,4,9,6,0,0,7,0,3,0,8,2] [] Required := by
  refine priced 10002 [(714,p 0x1931492a4a0e4cf18a40a51852882942),(715,p 0x3262924c941c89e3148),(357,p 0x2a52924c941c7962948)] ?_
  decide +kernel

theorem step222041 : Forces 13 101 12 [1,4,0,6,9,0,7,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step222042 : Forces 13 101 12 [1,4,11,6,9,0,7,0,3,0,8,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step315258 : Forces 13 101 13 [1,4,0,6,9,11,7,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315259 : Forces 13 101 13 [1,4,12,6,9,11,7,0,3,0,8,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step315260 : Forces 13 101 13 [1,4,0,6,9,11,7,12,3,0,8,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step315261 : Forces 13 101 13 [1,4,0,6,9,11,7,0,3,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step222043 : Forces 13 101 12 [1,4,0,6,9,11,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315260⟩, True.intro⟩, step315261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222044 : Forces 13 101 12 [1,4,0,6,9,0,7,11,3,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step315262 : Forces 13 101 13 [1,4,0,6,9,0,7,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step315263 : Forces 13 101 13 [1,4,12,6,9,0,7,0,3,11,8,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step315264 : Forces 13 101 13 [1,4,0,6,9,12,7,0,3,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step315265 : Forces 13 101 13 [1,4,0,6,9,0,7,12,3,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step222045 : Forces 13 101 12 [1,4,0,6,9,0,7,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step315262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315263⟩, True.intro⟩, True.intro⟩, step315264⟩, True.intro⟩, step315265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143990 : Forces 13 101 11 [1,4,0,6,9,0,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222042⟩, True.intro⟩, True.intro⟩, step222043⟩, True.intro⟩, step222044⟩, True.intro⟩, step222045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83156 : Forces 13 101 10 [1,4,0,6,9,0,7,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step143990
  decide +kernel

theorem step222046 : Forces 13 101 12 [1,4,0,6,0,9,7,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step222047 : Forces 13 101 12 [1,4,11,6,0,9,7,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step315266 : Forces 13 101 13 [1,4,0,6,11,9,7,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315267 : Forces 13 101 13 [1,4,12,6,11,9,7,0,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315268 : Forces 13 101 13 [1,4,0,6,11,9,7,12,3,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step315269 : Forces 13 101 13 [1,4,0,6,11,9,7,0,3,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step222048 : Forces 13 101 12 [1,4,0,6,11,9,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315268⟩, True.intro⟩, step315269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315270 : Forces 13 101 13 [1,4,0,6,0,9,7,11,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315271 : Forces 13 101 13 [1,4,12,6,0,9,7,11,3,0,8,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step315272 : Forces 13 101 13 [1,4,0,6,12,9,7,11,3,0,8,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step315273 : Forces 13 101 13 [1,4,0,6,0,9,7,11,3,12,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step222049 : Forces 13 101 12 [1,4,0,6,0,9,7,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step315270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315271⟩, True.intro⟩, step315272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315274 : Forces 13 101 13 [1,4,0,6,0,9,7,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step315275 : Forces 13 101 13 [1,4,12,6,0,9,7,0,3,11,8,2] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step315276 : Forces 13 101 13 [1,4,0,6,12,9,7,0,3,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step315277 : Forces 13 101 13 [1,4,0,6,0,9,7,12,3,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step222050 : Forces 13 101 12 [1,4,0,6,0,9,7,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step315274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315275⟩, True.intro⟩, step315276⟩, True.intro⟩, True.intro⟩, step315277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143991 : Forces 13 101 11 [1,4,0,6,0,9,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222047⟩, True.intro⟩, step222048⟩, True.intro⟩, True.intro⟩, step222049⟩, True.intro⟩, step222050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83157 : Forces 13 101 10 [1,4,0,6,0,9,7,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step143991
  decide +kernel

theorem step222051 : Forces 13 101 12 [1,4,0,6,0,0,7,9,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step222052 : Forces 13 101 12 [1,4,11,6,0,0,7,9,3,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step222053 : Forces 13 101 12 [1,4,0,6,11,0,7,9,3,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step385504 : Forces 13 101 14 [1,4,0,6,0,11,7,9,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385505 : Forces 13 101 14 [1,4,13,6,0,11,7,9,3,0,8,2] [] Required := by
  refine collision 2 4 6 9 19 ?_
  decide +kernel

theorem step385506 : Forces 13 101 14 [1,4,0,6,13,11,7,9,3,0,8,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step385507 : Forces 13 101 14 [1,4,0,6,0,11,7,9,3,13,8,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step315278 : Forces 13 101 13 [1,4,0,6,0,11,7,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step385504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385505⟩, True.intro⟩, step385506⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222054 : Forces 13 101 12 [1,4,0,6,0,11,7,9,3,0,8,2] [] Required := by
  refine advance 7 9 ?_ step315278
  decide +kernel

theorem step222055 : Forces 13 101 12 [1,4,0,6,0,0,7,9,3,11,8,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step143992 : Forces 13 101 11 [1,4,0,6,0,0,7,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step222051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222052⟩, True.intro⟩, step222053⟩, step222054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83158 : Forces 13 101 10 [1,4,0,6,0,0,7,9,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step143992
  decide +kernel

theorem step83159 : Forces 13 101 10 [1,4,0,6,0,0,7,0,3,9,8,2] [] Required := by
  refine priced 25 [(1,p 0x64a41c99e39482c418820c2),(3,p 0x54941c79e314824418820c2),(2,p 0x1a294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step39914 : Forces 13 101 9 [1,4,0,6,0,0,7,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83155⟩, True.intro⟩, step83156⟩, step83157⟩, True.intro⟩, step83158⟩, True.intro⟩, step83159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18000 : Forces 13 101 8 [1,4,0,6,0,0,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step39908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39909⟩, True.intro⟩, step39910⟩, step39911⟩, True.intro⟩, step39912⟩, True.intro⟩, step39913⟩, step39914⟩, True.intro⟩
  decide +kernel

end Pure13L101
