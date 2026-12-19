import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35319 : Forces 13 101 9 [1,0,7,3,0,0,5,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a2394814a3162882),(1,p 0x32ca64a0e44f18a4122082),(1,p 0x329a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step35320 : Forces 13 101 9 [1,8,7,3,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step35321 : Forces 13 101 9 [1,0,7,3,8,0,5,0,0,0,4,2] [] Required := by
  refine priced 100 [(3,p 0x32cb2620e4c8314418820c31a3082),(1,p 0x32cb2620e44831439881cc3162882),(4,p 0x19655250722398a18c4162882),(2,p 0x19653250722398a18c4122082),(3,p 0xcaa990838f18c5122082)] ?_
  decide +kernel

theorem step75218 : Forces 13 101 10 [1,0,7,3,0,8,5,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step75219 : Forces 13 101 10 [1,9,7,3,0,8,5,0,0,0,4,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step75220 : Forces 13 101 10 [1,0,7,3,9,8,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step211520 : Forces 13 101 12 [1,0,7,3,0,8,5,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step211521 : Forces 13 101 12 [1,11,7,3,0,8,5,9,0,0,4,2] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step211522 : Forces 13 101 12 [1,0,7,3,11,8,5,9,0,0,4,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step211523 : Forces 13 101 12 [1,0,7,3,0,8,5,9,11,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x32629229481e394818a3122082),(1,p 0x32629229481e314814a3122082),(1,p 0x1931491e314814a3122082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step304093 : Forces 13 101 13 [1,0,7,3,0,8,5,9,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step304094 : Forces 13 101 13 [1,12,7,3,0,8,5,9,0,11,4,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step304095 : Forces 13 101 13 [1,0,7,3,12,8,5,9,0,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step304096 : Forces 13 101 13 [1,0,7,3,0,8,5,9,12,11,4,2] [] Required := by
  refine priced 10001 [(385,p 0x2241481ca3162882),(384,p 0x1e394814a3122082),(2308,p 0x14a50a1082)] ?_
  decide +kernel

theorem step211524 : Forces 13 101 12 [1,0,7,3,0,8,5,9,0,11,4,2] [] Required := by
  refine splitGap ?_ step304093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step304094⟩, True.intro⟩, True.intro⟩, step304095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135108 : Forces 13 101 11 [1,0,7,3,0,8,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step211520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step211521⟩, True.intro⟩, True.intro⟩, step211522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211523⟩, step211524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75221 : Forces 13 101 10 [1,0,7,3,0,8,5,9,0,0,4,2] [] Required := by
  refine advance 2 4 ?_ step135108
  decide +kernel

theorem step75222 : Forces 13 101 10 [1,0,7,3,0,8,5,0,9,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x1931492a4a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314818a3122082),(1,p 0x193149264a0e25061a294814a3122082)] ?_
  decide +kernel

theorem step75223 : Forces 13 101 10 [1,0,7,3,0,8,5,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step35322 : Forces 13 101 9 [1,0,7,3,0,8,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step75218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75219⟩, True.intro⟩, True.intro⟩, step75220⟩, True.intro⟩, True.intro⟩, step75221⟩, step75222⟩, step75223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35323 : Forces 13 101 9 [1,0,7,3,0,0,5,8,0,0,4,2] [] Required := by
  refine priced 10002 [(588,p 0x32c98940c49c9a241481ca3162882),(294,p 0x32a92940949c89a294814a3122082),(589,p 0xca64a5044b14a4122082)] ?_
  decide +kernel

theorem step35324 : Forces 13 101 9 [1,0,7,3,0,0,5,0,8,0,4,2] [] Required := by
  refine priced 10000 [(200,p 0x32629264c41c9a241481ca3162882),(200,p 0x3262924c941c99e314814a3122082),(733,p 0x3262924c941c89e314814a3122082),(67,p 0x3262924c941c89a294814a3122082),(333,p 0x3252924c941c89a294814a3122082),(67,p 0x3252924c941c896294814a3122082)] ?_
  decide +kernel

theorem step35325 : Forces 13 101 9 [1,0,7,3,0,0,5,0,0,8,4,2] [] Required := by
  refine priced 10000 [(270,p 0x1964c41c9a241481ca3162882),(135,p 0x1954941c89e314814a3122082),(676,p 0x194c941c89e314814a3122082),(135,p 0x194c941c89a294814a3122082),(406,p 0x9a2420e3cb14a40e1882),(270,p 0x26890838f14a50a1082)] ?_
  decide +kernel

theorem step15802 : Forces 13 101 8 [1,0,7,3,0,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35320⟩, True.intro⟩, True.intro⟩, step35321⟩, step35322⟩, True.intro⟩, step35323⟩, step35324⟩, step35325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35326 : Forces 13 101 9 [1,0,0,3,7,0,5,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step211525 : Forces 13 101 12 [1,8,0,3,7,0,5,0,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step211526 : Forces 13 101 12 [1,8,11,3,7,0,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step304097 : Forces 13 101 13 [1,8,0,3,7,11,5,0,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step304098 : Forces 13 101 13 [1,8,12,3,7,11,5,0,0,0,4,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step377397 : Forces 13 101 14 [1,8,0,3,7,11,5,12,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step377398 : Forces 13 101 14 [1,8,13,3,7,11,5,12,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step377399 : Forces 13 101 14 [1,8,0,3,7,11,5,12,13,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524529034518828c2)] ?_
  decide +kernel

theorem step377400 : Forces 13 101 14 [1,8,0,3,7,11,5,12,0,13,4,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step304099 : Forces 13 101 13 [1,8,0,3,7,11,5,12,0,0,4,2] [] Required := by
  refine splitGap ?_ step377397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377399⟩, step377400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304100 : Forces 13 101 13 [1,8,0,3,7,11,5,0,12,0,4,2] [] Required := by
  refine priced 10004 [(244,p 0xc98a49931071283094144a083c618830c2),(976,p 0x3262924c941c420c2c418820c2),(1219,p 0xa5284210)] ?_
  decide +kernel

theorem step304101 : Forces 13 101 13 [1,8,0,3,7,11,5,0,0,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step211527 : Forces 13 101 12 [1,8,0,3,7,11,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step304097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304099⟩, step304100⟩, step304101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304102 : Forces 13 101 13 [1,8,0,3,7,0,5,11,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step304103 : Forces 13 101 13 [1,8,12,3,7,0,5,11,0,0,4,2] [] Required := by
  refine priced 9999 [(224,p 0x1964c4a0624e4c83144188),(289,p 0x1964a4a04a4e4483144188),(833,p 0x196494a04a4e4473143188),(64,p 0x6494a4398c),(32,p 0xc528318c)] ?_
  decide +kernel

theorem step304104 : Forces 13 101 13 [1,8,0,3,7,12,5,11,0,0,4,2] [] Required := by
  refine priced 4999 [(345,p 0x32c98940a49c4a4c34518828c2),(172,p 0x1964a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step377401 : Forces 13 101 14 [1,8,0,3,7,0,5,11,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step377402 : Forces 13 101 14 [1,8,13,3,7,0,5,11,12,0,4,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step377403 : Forces 13 101 14 [1,8,0,3,7,13,5,11,12,0,4,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step418420 : Forces 13 101 15 [1,8,0,3,7,0,5,11,12,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418421 : Forces 13 101 15 [1,8,14,3,7,0,5,11,12,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step418422 : Forces 13 101 15 [1,8,0,3,7,14,5,11,12,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step377404 : Forces 13 101 14 [1,8,0,3,7,0,5,11,12,13,4,2] [] Required := by
  refine splitGap ?_ step418420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418421⟩, True.intro⟩, True.intro⟩, step418422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304105 : Forces 13 101 13 [1,8,0,3,7,0,5,11,12,0,4,2] [] Required := by
  refine splitGap ?_ step377401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377402⟩, True.intro⟩, True.intro⟩, step377403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304106 : Forces 13 101 13 [1,8,0,3,7,0,5,11,0,12,4,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step211528 : Forces 13 101 12 [1,8,0,3,7,0,5,11,0,0,4,2] [] Required := by
  refine splitGap ?_ step304102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304103⟩, True.intro⟩, True.intro⟩, step304104⟩, True.intro⟩, True.intro⟩, step304105⟩, step304106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304107 : Forces 13 101 13 [1,8,0,3,7,0,5,0,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304108 : Forces 13 101 13 [1,8,12,3,7,0,5,0,11,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step377405 : Forces 13 101 14 [1,8,0,3,7,12,5,0,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377406 : Forces 13 101 14 [1,8,13,3,7,12,5,0,11,0,4,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step377407 : Forces 13 101 14 [1,8,0,3,7,12,5,13,11,0,4,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step377408 : Forces 13 101 14 [1,8,0,3,7,12,5,0,11,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step304109 : Forces 13 101 13 [1,8,0,3,7,12,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step377405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377407⟩, True.intro⟩, step377408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377409 : Forces 13 101 14 [1,8,0,3,7,0,5,12,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step377410 : Forces 13 101 14 [1,8,13,3,7,0,5,12,11,0,4,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step377411 : Forces 13 101 14 [1,8,0,3,7,13,5,12,11,0,4,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step377412 : Forces 13 101 14 [1,8,0,3,7,0,5,12,11,13,4,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step304110 : Forces 13 101 13 [1,8,0,3,7,0,5,12,11,0,4,2] [] Required := by
  refine splitGap ?_ step377409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377410⟩, True.intro⟩, True.intro⟩, step377411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377413 : Forces 13 101 14 [1,8,0,3,7,0,5,0,11,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step377414 : Forces 13 101 14 [1,8,13,3,7,0,5,0,11,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step377415 : Forces 13 101 14 [1,8,0,3,7,13,5,0,11,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step377416 : Forces 13 101 14 [1,8,0,3,7,0,5,13,11,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step304111 : Forces 13 101 13 [1,8,0,3,7,0,5,0,11,12,4,2] [] Required := by
  refine splitGap ?_ step377413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377414⟩, True.intro⟩, True.intro⟩, step377415⟩, True.intro⟩, step377416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211529 : Forces 13 101 12 [1,8,0,3,7,0,5,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step304107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304108⟩, True.intro⟩, True.intro⟩, step304109⟩, True.intro⟩, step304110⟩, True.intro⟩, step304111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304112 : Forces 13 101 13 [1,8,0,3,7,0,5,0,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304113 : Forces 13 101 13 [1,8,12,3,7,0,5,0,0,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step304114 : Forces 13 101 13 [1,8,0,3,7,12,5,0,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step304115 : Forces 13 101 13 [1,8,0,3,7,0,5,12,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step377417 : Forces 13 101 14 [1,8,0,3,7,0,5,0,12,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step377418 : Forces 13 101 14 [1,8,13,3,7,0,5,0,12,11,4,2] [] Required := by
  refine collision 2 5 8 10 23 ?_
  decide +kernel

theorem step377419 : Forces 13 101 14 [1,8,0,3,7,13,5,0,12,11,4,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step418423 : Forces 13 101 15 [1,8,0,3,7,0,5,13,12,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step418424 : Forces 13 101 15 [1,8,14,3,7,0,5,13,12,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418425 : Forces 13 101 15 [1,8,0,3,7,14,5,13,12,11,4,2] [] Required := by
  refine collision 3 7 8 12 29 ?_
  decide +kernel

theorem step377420 : Forces 13 101 14 [1,8,0,3,7,0,5,13,12,11,4,2] [] Required := by
  refine splitGap ?_ step418423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418424⟩, True.intro⟩, True.intro⟩, step418425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304116 : Forces 13 101 13 [1,8,0,3,7,0,5,0,12,11,4,2] [] Required := by
  refine splitGap ?_ step377417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377418⟩, True.intro⟩, True.intro⟩, step377419⟩, True.intro⟩, step377420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211530 : Forces 13 101 12 [1,8,0,3,7,0,5,0,0,11,4,2] [] Required := by
  refine splitGap ?_ step304112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304113⟩, True.intro⟩, True.intro⟩, step304114⟩, True.intro⟩, step304115⟩, step304116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135109 : Forces 13 101 11 [1,8,0,3,7,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step211525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211526⟩, True.intro⟩, True.intro⟩, step211527⟩, True.intro⟩, step211528⟩, step211529⟩, step211530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75224 : Forces 13 101 10 [1,8,0,3,7,0,5,0,0,0,4,2] [] Required := by
  refine advance 3 5 ?_ step135109
  decide +kernel

theorem step35327 : Forces 13 101 9 [1,8,0,3,7,0,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step75224
  decide +kernel

theorem step35328 : Forces 13 101 9 [1,0,8,3,7,0,5,0,0,0,4,2] [] Required := by
  refine priced 100 [(3,p 0x32cb2620e4c8314418820c31a3082),(1,p 0x32cb2620e44831439881cc3162882),(4,p 0x19655250722398a18c4162882),(2,p 0x19653250722398a18c4122082),(3,p 0xcaa990838f18c5122082)] ?_
  decide +kernel

theorem step35329 : Forces 13 101 9 [1,0,0,3,7,8,5,0,0,0,4,2] [] Required := by
  refine priced 9999 [(222,p 0x32cb2520e25061082884107962882),(222,p 0x32cae4a0e25061082884106922082),(889,p 0xcb299283884184922082),(223,p 0xca6890838841848a1082)] ?_
  decide +kernel

theorem step35330 : Forces 13 101 9 [1,0,0,3,7,0,5,8,0,0,4,2] [] Required := by
  refine priced 21 [(1,p 0x32c98940b49c89062883107962882),(1,p 0x32c98940a49c89062883106962882)] ?_
  decide +kernel

theorem step35331 : Forces 13 101 9 [1,0,0,3,7,0,5,0,8,0,4,2] [] Required := by
  refine priced 10004 [(385,p 0x32629264c41c99062883107962882),(192,p 0x32629254941c88e62873105962882),(577,p 0x32629254941c88e62873105922082),(961,p 0xa1082)] ?_
  decide +kernel

theorem step75225 : Forces 13 101 10 [1,0,0,3,7,0,5,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c99062873105962882),(1,p 0x194c941c88e62863104922082),(1,p 0x9a6420e3c631438e1882)] ?_
  decide +kernel

theorem step75226 : Forces 13 101 10 [1,9,0,3,7,0,5,0,0,8,4,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step75227 : Forces 13 101 10 [1,0,9,3,7,0,5,0,0,8,4,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step75228 : Forces 13 101 10 [1,0,0,3,7,9,5,0,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step75229 : Forces 13 101 10 [1,0,0,3,7,0,5,9,0,8,4,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step75230 : Forces 13 101 10 [1,0,0,3,7,0,5,0,9,8,4,2] [] Required := by
  refine priced 10002 [(460,p 0x64c41c99062883107962882),(689,p 0x54941c78e62873105922082),(58,p 0x44841c78e628731048a1082),(1034,p 0xa1082)] ?_
  decide +kernel

theorem step35332 : Forces 13 101 9 [1,0,0,3,7,0,5,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step75225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75226⟩, step75227⟩, True.intro⟩, True.intro⟩, step75228⟩, True.intro⟩, step75229⟩, step75230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15803 : Forces 13 101 8 [1,0,0,3,7,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35327⟩, step35328⟩, True.intro⟩, True.intro⟩, step35329⟩, True.intro⟩, step35330⟩, step35331⟩, step35332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35333 : Forces 13 101 9 [1,0,0,3,0,7,5,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step135110 : Forces 13 101 11 [1,8,0,3,0,7,5,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step135111 : Forces 13 101 11 [1,8,10,3,0,7,5,0,0,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x6594c941c420c3c72902946),(1,p 0x32ca64a0e21061e3148),(2,p 0x32aa6420e21061a3148),(2,p 0x264210)] ?_
  decide +kernel

theorem step135112 : Forces 13 101 11 [1,8,0,3,10,7,5,0,0,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0xcb29928388418420a2c418820c2),(1428,p 0xaa64210)] ?_
  decide +kernel

theorem step211531 : Forces 13 101 12 [1,8,0,3,0,7,5,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211532 : Forces 13 101 12 [1,8,11,3,0,7,5,10,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step211533 : Forces 13 101 12 [1,8,0,3,11,7,5,10,0,0,4,2] [] Required := by
  refine priced 9999 [(357,p 0xcb2625031271893094944a4844718838c2),(357,p 0x32c94940949c4a4c34418820c2),(715,p 0x6494a420c6)] ?_
  decide +kernel

theorem step377421 : Forces 13 101 14 [1,8,0,3,0,7,5,10,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377422 : Forces 13 101 14 [1,8,13,3,0,7,5,10,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step377423 : Forces 13 101 14 [1,8,0,3,13,7,5,10,11,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step418426 : Forces 13 101 15 [1,8,0,3,0,7,5,10,11,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step418427 : Forces 13 101 15 [1,8,14,3,0,7,5,10,11,13,4,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step418428 : Forces 13 101 15 [1,8,0,3,14,7,5,10,11,13,4,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step377424 : Forces 13 101 14 [1,8,0,3,0,7,5,10,11,13,4,2] [] Required := by
  refine splitGap ?_ step418426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418427⟩, True.intro⟩, step418428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304117 : Forces 13 101 13 [1,8,0,3,0,7,5,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step377421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377422⟩, True.intro⟩, step377423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211534 : Forces 13 101 12 [1,8,0,3,0,7,5,10,11,0,4,2] [] Required := by
  refine advance 5 7 ?_ step304117
  decide +kernel

theorem step211535 : Forces 13 101 12 [1,8,0,3,0,7,5,10,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step135113 : Forces 13 101 11 [1,8,0,3,0,7,5,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step211531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211532⟩, True.intro⟩, step211533⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211534⟩, step211535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211536 : Forces 13 101 12 [1,8,0,3,0,7,5,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step211537 : Forces 13 101 12 [1,8,11,3,0,7,5,0,10,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c3c72902946),(834,p 0x193149264a0e21061e3148),(833,p 0x4210)] ?_
  decide +kernel

theorem step211538 : Forces 13 101 12 [1,8,0,3,11,7,5,0,10,0,4,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a49931071883094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step377425 : Forces 13 101 14 [1,8,0,3,0,7,5,11,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377426 : Forces 13 101 14 [1,8,13,3,0,7,5,11,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step377427 : Forces 13 101 14 [1,8,0,3,13,7,5,11,10,0,4,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step377428 : Forces 13 101 14 [1,8,0,3,0,7,5,11,10,13,4,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step304118 : Forces 13 101 13 [1,8,0,3,0,7,5,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step377425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377426⟩, True.intro⟩, step377427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211539 : Forces 13 101 12 [1,8,0,3,0,7,5,11,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step304118
  decide +kernel

theorem step377429 : Forces 13 101 14 [1,8,0,3,0,7,5,0,10,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step377430 : Forces 13 101 14 [1,8,13,3,0,7,5,0,10,11,4,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step377431 : Forces 13 101 14 [1,8,0,3,13,7,5,0,10,11,4,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step377432 : Forces 13 101 14 [1,8,0,3,0,7,5,13,10,11,4,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step304119 : Forces 13 101 13 [1,8,0,3,0,7,5,0,10,11,4,2] [] Required := by
  refine splitGap ?_ step377429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377430⟩, True.intro⟩, step377431⟩, True.intro⟩, True.intro⟩, step377432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211540 : Forces 13 101 12 [1,8,0,3,0,7,5,0,10,11,4,2] [] Required := by
  refine advance 5 7 ?_ step304119
  decide +kernel

theorem step135114 : Forces 13 101 11 [1,8,0,3,0,7,5,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step211536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211537⟩, True.intro⟩, step211538⟩, True.intro⟩, True.intro⟩, step211539⟩, True.intro⟩, step211540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211541 : Forces 13 101 12 [1,8,0,3,0,7,5,0,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step211542 : Forces 13 101 12 [1,8,11,3,0,7,5,0,0,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step211543 : Forces 13 101 12 [1,8,0,3,11,7,5,0,0,10,4,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step211544 : Forces 13 101 12 [1,8,0,3,0,7,5,11,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step377433 : Forces 13 101 14 [1,8,0,3,0,7,5,0,11,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step377434 : Forces 13 101 14 [1,8,13,3,0,7,5,0,11,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step377435 : Forces 13 101 14 [1,8,0,3,13,7,5,0,11,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step377436 : Forces 13 101 14 [1,8,0,3,0,7,5,13,11,10,4,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step304120 : Forces 13 101 13 [1,8,0,3,0,7,5,0,11,10,4,2] [] Required := by
  refine splitGap ?_ step377433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377434⟩, True.intro⟩, step377435⟩, True.intro⟩, True.intro⟩, step377436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211545 : Forces 13 101 12 [1,8,0,3,0,7,5,0,11,10,4,2] [] Required := by
  refine advance 5 7 ?_ step304120
  decide +kernel

theorem step135115 : Forces 13 101 11 [1,8,0,3,0,7,5,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step211541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211542⟩, True.intro⟩, step211543⟩, True.intro⟩, True.intro⟩, step211544⟩, step211545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75231 : Forces 13 101 10 [1,8,0,3,0,7,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step135110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135111⟩, True.intro⟩, step135112⟩, True.intro⟩, True.intro⟩, step135113⟩, step135114⟩, step135115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35334 : Forces 13 101 9 [1,8,0,3,0,7,5,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step75231
  decide +kernel

theorem step75232 : Forces 13 101 10 [1,0,8,3,0,7,5,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step75233 : Forces 13 101 10 [1,9,8,3,0,7,5,0,0,0,4,2] [] Required := by
  refine priced 9999 [(222,p 0x19653250712830f1ca40c51852882942),(889,p 0x32ca64a0e21061e3148),(1111,p 0x194d321071a2948),(889,p 0x264210)] ?_
  decide +kernel

theorem step75234 : Forces 13 101 10 [1,0,8,3,9,7,5,0,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step135116 : Forces 13 101 11 [1,0,8,3,0,7,5,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step135117 : Forces 13 101 11 [1,10,8,3,0,7,5,9,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step135118 : Forces 13 101 11 [1,0,8,3,10,7,5,9,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 21 ?_
  decide +kernel

theorem step135119 : Forces 13 101 11 [1,0,8,3,0,7,5,9,10,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x3262922d481e394818a3122082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step135120 : Forces 13 101 11 [1,0,8,3,0,7,5,9,0,10,4,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step75235 : Forces 13 101 10 [1,0,8,3,0,7,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step135116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135117⟩, True.intro⟩, True.intro⟩, step135118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135119⟩, step135120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75236 : Forces 13 101 10 [1,0,8,3,0,7,5,0,9,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e394814a3122082)] ?_
  decide +kernel

theorem step75237 : Forces 13 101 10 [1,0,8,3,0,7,5,0,0,9,4,2] [] Required := by
  refine priced 10000 [(833,p 0xcaa4a0e25061e394818a3122082),(417,p 0xca6420e21061e394818a3122082),(1250,p 0x4d121070a1082)] ?_
  decide +kernel

theorem step35335 : Forces 13 101 9 [1,0,8,3,0,7,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step75232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75233⟩, True.intro⟩, True.intro⟩, step75234⟩, True.intro⟩, True.intro⟩, step75235⟩, step75236⟩, step75237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35336 : Forces 13 101 9 [1,0,0,3,8,7,5,0,0,0,4,2] [] Required := by
  refine priced 9999 [(222,p 0x32cb2520e25061082884107962882),(222,p 0x32cae4a0e25061082884106922082),(889,p 0xcb299283884184922082),(223,p 0xca6890838841848a1082)] ?_
  decide +kernel

theorem step75238 : Forces 13 101 10 [1,0,0,3,0,7,5,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step211546 : Forces 13 101 12 [1,9,0,3,0,7,5,8,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211547 : Forces 13 101 12 [1,9,11,3,0,7,5,8,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step211548 : Forces 13 101 12 [1,9,0,3,11,7,5,8,0,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x32c98940949c4a4c34518828c2),(834,p 0x194c94a020c6)] ?_
  decide +kernel

theorem step418429 : Forces 13 101 15 [1,9,0,3,0,7,5,8,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step418430 : Forces 13 101 15 [1,9,14,3,0,7,5,8,11,0,4,2] [] Required := by
  refine collision 0 3 6 9 24 ?_
  decide +kernel

theorem step418431 : Forces 13 101 15 [1,9,0,3,14,7,5,8,11,0,4,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step418432 : Forces 13 101 15 [1,9,0,3,0,7,5,8,11,14,4,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step377437 : Forces 13 101 14 [1,9,0,3,0,7,5,8,11,0,4,2] [] Required := by
  refine splitGap ?_ step418429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418430⟩, True.intro⟩, step418431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304121 : Forces 13 101 13 [1,9,0,3,0,7,5,8,11,0,4,2] [] Required := by
  refine advance 6 8 ?_ step377437
  decide +kernel

theorem step211549 : Forces 13 101 12 [1,9,0,3,0,7,5,8,11,0,4,2] [] Required := by
  refine advance 5 7 ?_ step304121
  decide +kernel

theorem step418433 : Forces 13 101 15 [1,9,0,3,0,7,5,8,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418434 : Forces 13 101 15 [1,9,14,3,0,7,5,8,0,11,4,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step418435 : Forces 13 101 15 [1,9,0,3,14,7,5,8,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step446680 : Forces 13 101 17 [1,9,0,3,0,7,5,8,14,11,4,2] [16] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step446681 : Forces 13 101 17 [1,9,16,3,0,7,5,8,14,11,4,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step446682 : Forces 13 101 17 [1,9,0,3,16,7,5,8,14,11,4,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step438593 : Forces 13 101 16 [1,9,0,3,0,7,5,8,14,11,4,2] [] Required := by
  refine splitGap ?_ step446680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446681⟩, True.intro⟩, step446682⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418436 : Forces 13 101 15 [1,9,0,3,0,7,5,8,14,11,4,2] [] Required := by
  refine advance 9 11 ?_ step438593
  decide +kernel

theorem step377438 : Forces 13 101 14 [1,9,0,3,0,7,5,8,0,11,4,2] [] Required := by
  refine splitGap ?_ step418433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418434⟩, True.intro⟩, step418435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304122 : Forces 13 101 13 [1,9,0,3,0,7,5,8,0,11,4,2] [] Required := by
  refine advance 6 8 ?_ step377438
  decide +kernel

theorem step211550 : Forces 13 101 12 [1,9,0,3,0,7,5,8,0,11,4,2] [] Required := by
  refine advance 5 7 ?_ step304122
  decide +kernel

theorem step135121 : Forces 13 101 11 [1,9,0,3,0,7,5,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step211546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211547⟩, True.intro⟩, step211548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211549⟩, step211550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75239 : Forces 13 101 10 [1,9,0,3,0,7,5,8,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135121
  decide +kernel

theorem step75240 : Forces 13 101 10 [1,0,9,3,0,7,5,8,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step75241 : Forces 13 101 10 [1,0,0,3,9,7,5,8,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step75242 : Forces 13 101 10 [1,0,0,3,0,7,5,8,9,0,4,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4c929079a3082),(689,p 0x64c52452903c62905922082),(690,p 0x38a1082)] ?_
  decide +kernel

theorem step75243 : Forces 13 101 10 [1,0,0,3,0,7,5,8,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step35337 : Forces 13 101 9 [1,0,0,3,0,7,5,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step75238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75239⟩, step75240⟩, True.intro⟩, step75241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75242⟩, step75243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35338 : Forces 13 101 9 [1,0,0,3,0,7,5,0,8,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step35339 : Forces 13 101 9 [1,0,0,3,0,7,5,0,0,8,4,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step15804 : Forces 13 101 8 [1,0,0,3,0,7,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35334⟩, step35335⟩, True.intro⟩, step35336⟩, True.intro⟩, True.intro⟩, step35337⟩, step35338⟩, step35339⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
