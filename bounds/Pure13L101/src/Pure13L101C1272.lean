import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37733 : Forces 13 101 9 [1,4,0,7,6,0,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831439882c518828c2),(1,p 0xcb2ca64a0e447314318824418820c2),(1,p 0x6594d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step37734 : Forces 13 101 9 [1,4,8,7,6,0,3,0,0,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step37735 : Forces 13 101 9 [1,4,0,7,6,8,3,0,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x6596552907128308414420834518828c2),(1,p 0x196594c941c420c24418820c2),(1,p 0x32aa64210)] ?_
  decide +kernel

theorem step37736 : Forces 13 101 9 [1,4,0,7,6,0,3,8,0,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x65964b4a0524e4c831441882c518828c2),(527,p 0x65964a4a0524e44831441882c518828c2),(526,p 0x195494a418c6),(526,p 0x325294)] ?_
  decide +kernel

theorem step79357 : Forces 13 101 10 [1,4,0,7,6,0,3,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79358 : Forces 13 101 10 [1,4,9,7,6,0,3,0,8,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step79359 : Forces 13 101 10 [1,4,0,7,6,9,3,0,8,0,0,2] [] Required := by
  refine priced 10004 [(50,p 0x32c98a499310718830a414520844718838c2),(148,p 0x32c98a499310718830a41452083c718838c2),(50,p 0x32c98a49529071283094144a083c718838c2),(1039,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step79360 : Forces 13 101 10 [1,4,0,7,6,0,3,9,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48a520528e4c831439882c518828c2),(1,p 0x325294)] ?_
  decide +kernel

theorem step79361 : Forces 13 101 10 [1,4,0,7,6,0,3,0,8,9,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d431692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step139758 : Forces 13 101 11 [1,4,0,7,6,0,3,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139759 : Forces 13 101 11 [1,4,10,7,6,0,3,0,8,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step139760 : Forces 13 101 11 [1,4,0,7,6,10,3,0,8,0,9,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step139761 : Forces 13 101 11 [1,4,0,7,6,0,3,10,8,0,9,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step310048 : Forces 13 101 13 [1,4,0,7,6,0,3,0,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310049 : Forces 13 101 13 [1,4,12,7,6,0,3,0,8,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step310050 : Forces 13 101 13 [1,4,0,7,6,12,3,0,8,10,9,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step310051 : Forces 13 101 13 [1,4,0,7,6,0,3,12,8,10,9,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314398834518828c2),(527,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step217067 : Forces 13 101 12 [1,4,0,7,6,0,3,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step310048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310049⟩, True.intro⟩, True.intro⟩, step310050⟩, True.intro⟩, step310051⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139762 : Forces 13 101 11 [1,4,0,7,6,0,3,0,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step217067
  decide +kernel

theorem step79362 : Forces 13 101 10 [1,4,0,7,6,0,3,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step139758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139759⟩, True.intro⟩, True.intro⟩, step139760⟩, True.intro⟩, step139761⟩, True.intro⟩, step139762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37737 : Forces 13 101 9 [1,4,0,7,6,0,3,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step79357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79358⟩, True.intro⟩, True.intro⟩, step79359⟩, True.intro⟩, step79360⟩, True.intro⟩, step79361⟩, step79362⟩, True.intro⟩
  decide +kernel

theorem step79363 : Forces 13 101 10 [1,4,0,7,6,0,3,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79364 : Forces 13 101 10 [1,4,9,7,6,0,3,0,0,8,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step79365 : Forces 13 101 10 [1,4,0,7,6,9,3,0,0,8,0,2] [] Required := by
  refine priced 28 [(1,p 0x3262d465931071483094144a083c718838c2),(1,p 0x19316a329928388418420a2c418820c2),(1,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step79366 : Forces 13 101 10 [1,4,0,7,6,0,3,9,0,8,0,2] [] Required := by
  refine priced 10000 [(139,p 0x3262d464c4a0624e4c831441882c518828c2),(139,p 0x3262d464c4a05a4e44831441882c518828c2),(694,p 0x3262d464a4a0524e44831441882c518828c2),(139,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step79367 : Forces 13 101 10 [1,4,0,7,6,0,3,0,9,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d431692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step139763 : Forces 13 101 11 [1,4,0,7,6,0,3,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step139764 : Forces 13 101 11 [1,4,10,7,6,0,3,0,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step139765 : Forces 13 101 11 [1,4,0,7,6,10,3,0,0,8,9,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step139766 : Forces 13 101 11 [1,4,0,7,6,0,3,10,0,8,9,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step310052 : Forces 13 101 13 [1,4,0,7,6,0,3,0,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310053 : Forces 13 101 13 [1,4,12,7,6,0,3,0,10,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step310054 : Forces 13 101 13 [1,4,0,7,6,12,3,0,10,8,9,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step310055 : Forces 13 101 13 [1,4,0,7,6,0,3,12,10,8,9,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314398834518828c2),(527,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step217068 : Forces 13 101 12 [1,4,0,7,6,0,3,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step310052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310053⟩, True.intro⟩, True.intro⟩, step310054⟩, True.intro⟩, step310055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139767 : Forces 13 101 11 [1,4,0,7,6,0,3,0,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step217068
  decide +kernel

theorem step79368 : Forces 13 101 10 [1,4,0,7,6,0,3,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step139763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139764⟩, True.intro⟩, True.intro⟩, step139765⟩, True.intro⟩, step139766⟩, step139767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37738 : Forces 13 101 9 [1,4,0,7,6,0,3,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step79363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79364⟩, True.intro⟩, True.intro⟩, step79365⟩, True.intro⟩, step79366⟩, step79367⟩, True.intro⟩, step79368⟩, True.intro⟩
  decide +kernel

theorem step79369 : Forces 13 101 10 [1,4,0,7,6,0,3,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79370 : Forces 13 101 10 [1,4,9,7,6,0,3,0,0,0,8,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step79371 : Forces 13 101 10 [1,4,0,7,6,9,3,0,0,0,8,2] [] Required := by
  refine priced 10003 [(1429,p 0xcb29928388418420a2c418820c2),(714,p 0x2a9a2420e),(714,p 0x2a4a52)] ?_
  decide +kernel

theorem step217069 : Forces 13 101 12 [1,4,0,7,6,0,3,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step217070 : Forces 13 101 12 [1,4,11,7,6,0,3,9,0,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step217071 : Forces 13 101 12 [1,4,0,7,6,11,3,9,0,0,8,2] [] Required := by
  refine priced 9998 [(833,p 0x32c94940949c4a4c34618830c2),(3334,p 0x2a4a52),(833,p 0x5294)] ?_
  decide +kernel

theorem step217072 : Forces 13 101 12 [1,4,0,7,6,0,3,9,11,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831441882c518828c2),(555,p 0xc98a48a520528e44831439882c518828c2)] ?_
  decide +kernel

theorem step420855 : Forces 13 101 15 [1,4,0,7,6,0,3,9,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step420856 : Forces 13 101 15 [1,4,14,7,6,0,3,9,0,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step420857 : Forces 13 101 15 [1,4,0,7,6,14,3,9,0,11,8,2] [] Required := by
  refine priced 9 [(1,p 0xc94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step439593 : Forces 13 101 16 [1,4,0,7,6,0,3,9,14,11,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step439594 : Forces 13 101 16 [1,4,15,7,6,0,3,9,14,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step439595 : Forces 13 101 16 [1,4,0,7,6,15,3,9,14,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step420858 : Forces 13 101 15 [1,4,0,7,6,0,3,9,14,11,8,2] [] Required := by
  refine splitGap ?_ step439593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439594⟩, True.intro⟩, True.intro⟩, step439595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381684 : Forces 13 101 14 [1,4,0,7,6,0,3,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step420855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420856⟩, True.intro⟩, True.intro⟩, step420857⟩, True.intro⟩, True.intro⟩, step420858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310056 : Forces 13 101 13 [1,4,0,7,6,0,3,9,0,11,8,2] [] Required := by
  refine advance 3 5 ?_ step381684
  decide +kernel

theorem step217073 : Forces 13 101 12 [1,4,0,7,6,0,3,9,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step310056
  decide +kernel

theorem step139768 : Forces 13 101 11 [1,4,0,7,6,0,3,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step217069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217070⟩, True.intro⟩, True.intro⟩, step217071⟩, True.intro⟩, True.intro⟩, step217072⟩, step217073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79372 : Forces 13 101 10 [1,4,0,7,6,0,3,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139768
  decide +kernel

theorem step217074 : Forces 13 101 12 [1,4,0,7,6,0,3,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217075 : Forces 13 101 12 [1,4,11,7,6,0,3,0,9,0,8,2] [] Required := by
  refine priced 10000 [(526,p 0x32629254941c89062873103186),(1053,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step310057 : Forces 13 101 13 [1,4,0,7,6,11,3,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step310058 : Forces 13 101 13 [1,4,12,7,6,11,3,0,9,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step310059 : Forces 13 101 13 [1,4,0,7,6,11,3,12,9,0,8,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step310060 : Forces 13 101 13 [1,4,0,7,6,11,3,0,9,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step217076 : Forces 13 101 12 [1,4,0,7,6,11,3,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step310057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310059⟩, True.intro⟩, step310060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217077 : Forces 13 101 12 [1,4,0,7,6,0,3,11,9,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step310061 : Forces 13 101 13 [1,4,0,7,6,0,3,0,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310062 : Forces 13 101 13 [1,4,12,7,6,0,3,0,9,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step310063 : Forces 13 101 13 [1,4,0,7,6,12,3,0,9,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step310064 : Forces 13 101 13 [1,4,0,7,6,0,3,12,9,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step217078 : Forces 13 101 12 [1,4,0,7,6,0,3,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step310061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310062⟩, True.intro⟩, True.intro⟩, step310063⟩, True.intro⟩, step310064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139769 : Forces 13 101 11 [1,4,0,7,6,0,3,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step217074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217075⟩, True.intro⟩, True.intro⟩, step217076⟩, True.intro⟩, step217077⟩, True.intro⟩, step217078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79373 : Forces 13 101 10 [1,4,0,7,6,0,3,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step139769
  decide +kernel

theorem step217079 : Forces 13 101 12 [1,4,0,7,6,0,3,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step217080 : Forces 13 101 12 [1,4,11,7,6,0,3,0,0,9,8,2] [] Required := by
  refine priced 16 [(2,p 0xca64a0e3c73143188),(3,p 0x4d121071a318a),(1,p 0x9a2420e)] ?_
  decide +kernel

theorem step217081 : Forces 13 101 12 [1,4,0,7,6,11,3,0,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step310065 : Forces 13 101 13 [1,4,0,7,6,0,3,11,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step310066 : Forces 13 101 13 [1,4,12,7,6,0,3,11,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step447312 : Forces 13 101 17 [1,4,0,7,6,12,3,11,0,9,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447313 : Forces 13 101 17 [1,4,16,7,6,12,3,11,0,9,8,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step447314 : Forces 13 101 17 [1,4,0,7,6,12,3,11,16,9,8,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step439596 : Forces 13 101 16 [1,4,0,7,6,12,3,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step447312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420859 : Forces 13 101 15 [1,4,0,7,6,12,3,11,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step439596
  decide +kernel

theorem step381685 : Forces 13 101 14 [1,4,0,7,6,12,3,11,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step420859
  decide +kernel

theorem step310067 : Forces 13 101 13 [1,4,0,7,6,12,3,11,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step381685
  decide +kernel

theorem step310068 : Forces 13 101 13 [1,4,0,7,6,0,3,11,12,9,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step217082 : Forces 13 101 12 [1,4,0,7,6,0,3,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step310065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310066⟩, True.intro⟩, True.intro⟩, step310067⟩, True.intro⟩, True.intro⟩, step310068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310069 : Forces 13 101 13 [1,4,0,7,6,0,3,0,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310070 : Forces 13 101 13 [1,4,12,7,6,0,3,0,11,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step310071 : Forces 13 101 13 [1,4,0,7,6,12,3,0,11,9,8,2] [] Required := by
  refine collision 3 7 8 11 28 ?_
  decide +kernel

theorem step420860 : Forces 13 101 15 [1,4,0,7,6,0,3,12,11,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step420861 : Forces 13 101 15 [1,4,14,7,6,0,3,12,11,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step420862 : Forces 13 101 15 [1,4,0,7,6,14,3,12,11,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step381686 : Forces 13 101 14 [1,4,0,7,6,0,3,12,11,9,8,2] [] Required := by
  refine splitGap ?_ step420860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420861⟩, True.intro⟩, True.intro⟩, step420862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310072 : Forces 13 101 13 [1,4,0,7,6,0,3,12,11,9,8,2] [] Required := by
  refine advance 3 5 ?_ step381686
  decide +kernel

theorem step217083 : Forces 13 101 12 [1,4,0,7,6,0,3,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step310069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310070⟩, True.intro⟩, True.intro⟩, step310071⟩, True.intro⟩, step310072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139770 : Forces 13 101 11 [1,4,0,7,6,0,3,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step217079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217080⟩, True.intro⟩, True.intro⟩, step217081⟩, True.intro⟩, step217082⟩, step217083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79374 : Forces 13 101 10 [1,4,0,7,6,0,3,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step139770
  decide +kernel

theorem step37739 : Forces 13 101 9 [1,4,0,7,6,0,3,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step79369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79370⟩, True.intro⟩, True.intro⟩, step79371⟩, True.intro⟩, step79372⟩, step79373⟩, step79374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16924 : Forces 13 101 8 [1,4,0,7,6,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step37733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37734⟩, True.intro⟩, True.intro⟩, step37735⟩, True.intro⟩, step37736⟩, step37737⟩, step37738⟩, step37739⟩, True.intro⟩
  decide +kernel

theorem step37740 : Forces 13 101 9 [1,4,0,0,6,7,3,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step37741 : Forces 13 101 9 [1,4,8,0,6,7,3,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step37742 : Forces 13 101 9 [1,4,0,8,6,7,3,0,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x6596552907128308414420834518828c2),(1,p 0x196594c941c420c24418820c2),(1,p 0x32aa64210)] ?_
  decide +kernel

theorem step37743 : Forces 13 101 9 [1,4,0,0,6,7,3,8,0,0,0,2] [] Required := by
  refine priced 9999 [(1333,p 0x32cae5250252712930f24418820c2),(667,p 0x32c9294891c318818c2)] ?_
  decide +kernel

theorem step79375 : Forces 13 101 10 [1,4,0,0,6,7,3,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step79376 : Forces 13 101 10 [1,4,9,0,6,7,3,0,8,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step79377 : Forces 13 101 10 [1,4,0,9,6,7,3,0,8,0,0,2] [] Required := by
  refine priced 10004 [(50,p 0x32c98a499310718830a414520844718838c2),(148,p 0x32c98a499310718830a41452083c718838c2),(50,p 0x32c98a49529071283094144a083c718838c2),(1039,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step79378 : Forces 13 101 10 [1,4,0,0,6,7,3,9,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step79379 : Forces 13 101 10 [1,4,0,0,6,7,3,0,8,9,0,2] [] Required := by
  refine priced 10006 [(139,p 0x3262d4316932620e31061482933c718838c2),(278,p 0x3262d4316932620e29061482913c718838c2),(1250,p 0x64c5a8890838b1c318818c2),(277,p 0xc5ac2108)] ?_
  decide +kernel

theorem step310073 : Forces 13 101 13 [1,4,0,0,6,7,3,0,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step310074 : Forces 13 101 13 [1,4,12,0,6,7,3,0,8,0,9,2] [] Required := by
  refine collision 1 3 4 7 16 ?_
  decide +kernel

theorem step310075 : Forces 13 101 13 [1,4,0,12,6,7,3,0,8,0,9,2] [] Required := by
  refine priced 10005 [(381,p 0xc98a499310714830a4144a083c718838c2),(286,p 0xc98a495290712830941442083c718838c2),(2381,p 0x5294)] ?_
  decide +kernel

theorem step310076 : Forces 13 101 13 [1,4,0,0,6,7,3,12,8,0,9,2] [] Required := by
  refine priced 10006 [(462,p 0xc98a48c520628e314616a29344718838c2),(307,p 0x19314914a40d24318818c2)] ?_
  decide +kernel

theorem step420863 : Forces 13 101 15 [1,4,0,0,6,7,3,0,8,12,9,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step420864 : Forces 13 101 15 [1,4,14,0,6,7,3,0,8,12,9,2] [] Required := by
  refine priced 2 [(1,p 0x44841c2908)] ?_
  decide +kernel

theorem step420865 : Forces 13 101 15 [1,4,0,14,6,7,3,0,8,12,9,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step420866 : Forces 13 101 15 [1,4,0,0,6,7,3,14,8,12,9,2] [] Required := by
  refine priced 3 [(1,p 0xd1c318818c2)] ?_
  decide +kernel

theorem step381687 : Forces 13 101 14 [1,4,0,0,6,7,3,0,8,12,9,2] [] Required := by
  refine splitGap ?_ step420863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420864⟩, step420865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310077 : Forces 13 101 13 [1,4,0,0,6,7,3,0,8,12,9,2] [] Required := by
  refine advance 4 6 ?_ step381687
  decide +kernel

theorem step217084 : Forces 13 101 12 [1,4,0,0,6,7,3,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step310073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310074⟩, step310075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310076⟩, True.intro⟩, step310077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139771 : Forces 13 101 11 [1,4,0,0,6,7,3,0,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step217084
  decide +kernel

theorem step79380 : Forces 13 101 10 [1,4,0,0,6,7,3,0,8,0,9,2] [] Required := by
  refine advance 5 7 ?_ step139771
  decide +kernel

theorem step37744 : Forces 13 101 9 [1,4,0,0,6,7,3,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step79375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79376⟩, step79377⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79378⟩, True.intro⟩, step79379⟩, step79380⟩, True.intro⟩
  decide +kernel

theorem step37745 : Forces 13 101 9 [1,4,0,0,6,7,3,0,0,8,0,2] [] Required := by
  refine priced 100 [(3,p 0x64c5a8cb2620e29061482913c718838c2),(1,p 0x64c5a8cb2620e29061482913c618830c2),(4,p 0x19316a2e990838d1c318818c2),(2,p 0x19316a2a890838d1c318818c2),(8,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step37746 : Forces 13 101 9 [1,4,0,0,6,7,3,0,0,0,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step16925 : Forces 13 101 8 [1,4,0,0,6,7,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step37740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37741⟩, step37742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37743⟩, step37744⟩, step37745⟩, step37746⟩, True.intro⟩
  decide +kernel

theorem step37747 : Forces 13 101 9 [1,4,0,0,6,0,3,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step79381 : Forces 13 101 10 [1,4,8,0,6,0,3,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step79382 : Forces 13 101 10 [1,4,8,9,6,0,3,7,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c83143988),(1,p 0x6596494a04a4e4473143188),(1,p 0x1965325281e318a)] ?_
  decide +kernel

theorem step79383 : Forces 13 101 10 [1,4,8,0,6,9,3,7,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step79384 : Forces 13 101 10 [1,4,8,0,6,0,3,7,9,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48a520528e4c931478a41852082902),(2,p 0x325294)] ?_
  decide +kernel

theorem step217085 : Forces 13 101 12 [1,4,8,0,6,0,3,7,0,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step217086 : Forces 13 101 12 [1,4,8,11,6,0,3,7,0,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step217087 : Forces 13 101 12 [1,4,8,0,6,11,3,7,0,9,0,2] [] Required := by
  refine priced 10000 [(476,p 0x19316a3262502d2714930a49488e41862083102),(1429,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step217088 : Forces 13 101 12 [1,4,8,0,6,0,3,7,11,9,0,2] [] Required := by
  refine priced 20 [(1,p 0x19316a18b48c5a062ce54931478a41852082902),(1,p 0xc98b50c5a462d04c831478a41852082902)] ?_
  decide +kernel

theorem step217089 : Forces 13 101 12 [1,4,8,0,6,0,3,7,0,9,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step139772 : Forces 13 101 11 [1,4,8,0,6,0,3,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step217085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217086⟩, True.intro⟩, step217087⟩, True.intro⟩, True.intro⟩, step217088⟩, True.intro⟩, step217089⟩, True.intro⟩
  decide +kernel

theorem step79385 : Forces 13 101 10 [1,4,8,0,6,0,3,7,0,9,0,2] [] Required := by
  refine advance 6 8 ?_ step139772
  decide +kernel

theorem step79386 : Forces 13 101 10 [1,4,8,0,6,0,3,7,0,0,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x195494a04a4e44831458a41842082102),(3333,p 0x2a4a52)] ?_
  decide +kernel

theorem step37748 : Forces 13 101 9 [1,4,8,0,6,0,3,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step79381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79382⟩, True.intro⟩, step79383⟩, True.intro⟩, True.intro⟩, step79384⟩, step79385⟩, step79386⟩, True.intro⟩
  decide +kernel

theorem step37749 : Forces 13 101 9 [1,4,0,8,6,0,3,7,0,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x65964b4a0524e4c831441882c518828c2),(527,p 0x65964a4a0524e44831441882c518828c2),(526,p 0x195494a418c6),(526,p 0x325294)] ?_
  decide +kernel

theorem step37750 : Forces 13 101 9 [1,4,0,0,6,8,3,7,0,0,0,2] [] Required := by
  refine priced 9999 [(1333,p 0x32cae5250252712930f24418820c2),(667,p 0x32c9294891c318818c2)] ?_
  decide +kernel

theorem step37751 : Forces 13 101 9 [1,4,0,0,6,0,3,7,8,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step79387 : Forces 13 101 10 [1,4,0,0,6,0,3,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step217090 : Forces 13 101 12 [1,4,9,0,6,0,3,7,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step217091 : Forces 13 101 12 [1,4,9,11,6,0,3,7,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a324a50252722398a),(1,p 0x19316a2a4a50252722398a)] ?_
  decide +kernel

theorem step217092 : Forces 13 101 12 [1,4,9,0,6,11,3,7,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step217093 : Forces 13 101 12 [1,4,9,0,6,0,3,7,11,8,0,2] [] Required := by
  refine priced 20 [(1,p 0x19316a18b48c5a062ce54931478a41852082902),(1,p 0xc98b50c5a462d04c831478a41852082902)] ?_
  decide +kernel

theorem step217094 : Forces 13 101 12 [1,4,9,0,6,0,3,7,0,8,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step139773 : Forces 13 101 11 [1,4,9,0,6,0,3,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step217090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217091⟩, True.intro⟩, step217092⟩, True.intro⟩, True.intro⟩, step217093⟩, True.intro⟩, step217094⟩, True.intro⟩
  decide +kernel

theorem step79388 : Forces 13 101 10 [1,4,9,0,6,0,3,7,0,8,0,2] [] Required := by
  refine advance 6 8 ?_ step139773
  decide +kernel

theorem step79389 : Forces 13 101 10 [1,4,0,9,6,0,3,7,0,8,0,2] [] Required := by
  refine priced 10000 [(139,p 0x3262d464c4a0624e4c831441882c518828c2),(139,p 0x3262d464c4a05a4e44831441882c518828c2),(694,p 0x3262d464a4a0524e44831441882c518828c2),(139,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step79390 : Forces 13 101 10 [1,4,0,0,6,9,3,7,0,8,0,2] [] Required := by
  refine priced 200 [(2,p 0x3262d464c4a0624e312618929544818840c2),(3,p 0x3262d464c4a0624e312614929544818840c2),(2,p 0x3262d464c4a0624e31261492953c618830c2),(28,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step79391 : Forces 13 101 10 [1,4,0,0,6,0,3,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step310078 : Forces 13 101 13 [1,4,0,0,6,0,3,7,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step310079 : Forces 13 101 13 [1,4,12,0,6,0,3,7,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step381688 : Forces 13 101 14 [1,4,0,12,6,0,3,7,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step381689 : Forces 13 101 14 [1,4,13,12,6,0,3,7,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step381690 : Forces 13 101 14 [1,4,0,12,6,13,3,7,0,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step381691 : Forces 13 101 14 [1,4,0,12,6,0,3,7,13,8,9,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step310080 : Forces 13 101 13 [1,4,0,12,6,0,3,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step381688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381689⟩, True.intro⟩, True.intro⟩, step381690⟩, True.intro⟩, True.intro⟩, step381691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381692 : Forces 13 101 14 [1,4,0,0,6,12,3,7,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step381693 : Forces 13 101 14 [1,4,13,0,6,12,3,7,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step381694 : Forces 13 101 14 [1,4,0,13,6,12,3,7,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step381695 : Forces 13 101 14 [1,4,0,0,6,12,3,7,13,8,9,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step310081 : Forces 13 101 13 [1,4,0,0,6,12,3,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step381692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step381693⟩, step381694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310082 : Forces 13 101 13 [1,4,0,0,6,0,3,7,12,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step217095 : Forces 13 101 12 [1,4,0,0,6,0,3,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step310078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310079⟩, step310080⟩, True.intro⟩, step310081⟩, True.intro⟩, True.intro⟩, step310082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139774 : Forces 13 101 11 [1,4,0,0,6,0,3,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step217095
  decide +kernel

theorem step79392 : Forces 13 101 10 [1,4,0,0,6,0,3,7,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step139774
  decide +kernel

theorem step37752 : Forces 13 101 9 [1,4,0,0,6,0,3,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step79387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79388⟩, step79389⟩, True.intro⟩, step79390⟩, True.intro⟩, True.intro⟩, step79391⟩, True.intro⟩, step79392⟩, True.intro⟩
  decide +kernel

theorem step37753 : Forces 13 101 9 [1,4,0,0,6,0,3,7,0,0,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step16926 : Forces 13 101 8 [1,4,0,0,6,0,3,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step37747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37748⟩, step37749⟩, True.intro⟩, step37750⟩, True.intro⟩, True.intro⟩, step37751⟩, step37752⟩, step37753⟩, True.intro⟩
  decide +kernel

end Pure13L101
