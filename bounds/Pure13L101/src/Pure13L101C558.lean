import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62859 : Forces 13 101 10 [1,3,0,0,8,0,6,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step116317 : Forces 13 101 11 [1,3,9,0,8,0,6,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step116318 : Forces 13 101 11 [1,3,9,10,8,0,6,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step116319 : Forces 13 101 11 [1,3,9,0,8,10,6,0,0,0,2,5] [] Required := by
  refine priced 10002 [(435,p 0x195d3250710830841478a41852082902),(1739,p 0x5d344841c2108),(2174,p 0x174c84202108),(1739,p 0x4c84202108)] ?_
  decide +kernel

theorem step116320 : Forces 13 101 11 [1,3,9,0,8,0,6,10,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0xb9294863182108),(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step185337 : Forces 13 101 12 [1,3,9,0,8,0,6,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step185338 : Forces 13 101 12 [1,3,9,11,8,0,6,0,10,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(833,p 0x4a10)] ?_
  decide +kernel

theorem step409609 : Forces 13 101 15 [1,3,9,0,8,11,6,0,10,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step409610 : Forces 13 101 15 [1,3,9,14,8,11,6,0,10,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step434616 : Forces 13 101 16 [1,3,9,0,8,11,6,14,10,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434617 : Forces 13 101 16 [1,3,9,15,8,11,6,14,10,0,2,5] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step434618 : Forces 13 101 16 [1,3,9,0,8,11,6,14,10,15,2,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step409611 : Forces 13 101 15 [1,3,9,0,8,11,6,14,10,0,2,5] [] Required := by
  refine splitGap ?_ step434616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409612 : Forces 13 101 15 [1,3,9,0,8,11,6,0,10,14,2,5] [] Required := by
  refine priced 1 [(1,p 0x84202108)] ?_
  decide +kernel

theorem step360310 : Forces 13 101 14 [1,3,9,0,8,11,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step409609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409611⟩, True.intro⟩, step409612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273508 : Forces 13 101 13 [1,3,9,0,8,11,6,0,10,0,2,5] [] Required := by
  refine advance 0 3 ?_ step360310
  decide +kernel

theorem step185339 : Forces 13 101 12 [1,3,9,0,8,11,6,0,10,0,2,5] [] Required := by
  refine advance 1 3 ?_ step273508
  decide +kernel

theorem step409613 : Forces 13 101 15 [1,3,9,0,8,0,6,11,10,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step409614 : Forces 13 101 15 [1,3,9,14,8,0,6,11,10,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step434619 : Forces 13 101 16 [1,3,9,0,8,14,6,11,10,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434620 : Forces 13 101 16 [1,3,9,15,8,14,6,11,10,0,2,5] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step434621 : Forces 13 101 16 [1,3,9,0,8,14,6,11,10,15,2,5] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step409615 : Forces 13 101 15 [1,3,9,0,8,14,6,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step434619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409616 : Forces 13 101 15 [1,3,9,0,8,0,6,11,10,14,2,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step360311 : Forces 13 101 14 [1,3,9,0,8,0,6,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step409613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409614⟩, True.intro⟩, step409615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273509 : Forces 13 101 13 [1,3,9,0,8,0,6,11,10,0,2,5] [] Required := by
  refine advance 0 3 ?_ step360311
  decide +kernel

theorem step185340 : Forces 13 101 12 [1,3,9,0,8,0,6,11,10,0,2,5] [] Required := by
  refine advance 1 3 ?_ step273509
  decide +kernel

theorem step185341 : Forces 13 101 12 [1,3,9,0,8,0,6,0,10,11,2,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step116321 : Forces 13 101 11 [1,3,9,0,8,0,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step185337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185338⟩, True.intro⟩, step185339⟩, True.intro⟩, step185340⟩, True.intro⟩, step185341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116322 : Forces 13 101 11 [1,3,9,0,8,0,6,0,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62860 : Forces 13 101 10 [1,3,9,0,8,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116318⟩, True.intro⟩, step116319⟩, True.intro⟩, step116320⟩, step116321⟩, step116322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116323 : Forces 13 101 11 [1,3,0,9,8,0,6,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step116324 : Forces 13 101 11 [1,3,10,9,8,0,6,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step185342 : Forces 13 101 12 [1,3,0,9,8,10,6,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step185343 : Forces 13 101 12 [1,3,11,9,8,10,6,0,0,0,2,5] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step185344 : Forces 13 101 12 [1,3,0,9,8,10,6,11,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step273510 : Forces 13 101 13 [1,3,0,9,8,10,6,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273511 : Forces 13 101 13 [1,3,12,9,8,10,6,0,11,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step273512 : Forces 13 101 13 [1,3,0,9,8,10,6,12,11,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step360312 : Forces 13 101 14 [1,3,0,9,8,10,6,0,11,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step360313 : Forces 13 101 14 [1,3,13,9,8,10,6,0,11,12,2,5] [] Required := by
  refine collision 2 5 8 12 30 ?_
  decide +kernel

theorem step360314 : Forces 13 101 14 [1,3,0,9,8,10,6,13,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step273513 : Forces 13 101 13 [1,3,0,9,8,10,6,0,11,12,2,5] [] Required := by
  refine splitGap ?_ step360312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185345 : Forces 13 101 12 [1,3,0,9,8,10,6,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step273510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273512⟩, True.intro⟩, step273513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185346 : Forces 13 101 12 [1,3,0,9,8,10,6,0,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116325 : Forces 13 101 11 [1,3,0,9,8,10,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step185342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185344⟩, step185345⟩, step185346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185347 : Forces 13 101 12 [1,3,0,9,8,0,6,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step185348 : Forces 13 101 12 [1,3,11,9,8,0,6,10,0,0,2,5] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step185349 : Forces 13 101 12 [1,3,0,9,8,11,6,10,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step273514 : Forces 13 101 13 [1,3,0,9,8,0,6,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step273515 : Forces 13 101 13 [1,3,12,9,8,0,6,10,11,0,2,5] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step360315 : Forces 13 101 14 [1,3,0,9,8,12,6,10,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360316 : Forces 13 101 14 [1,3,13,9,8,12,6,10,11,0,2,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step360317 : Forces 13 101 14 [1,3,0,9,8,12,6,10,11,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step273516 : Forces 13 101 13 [1,3,0,9,8,12,6,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step360315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273517 : Forces 13 101 13 [1,3,0,9,8,0,6,10,11,12,2,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step185350 : Forces 13 101 12 [1,3,0,9,8,0,6,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step273514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273515⟩, True.intro⟩, True.intro⟩, step273516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273518 : Forces 13 101 13 [1,3,0,9,8,0,6,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step273519 : Forces 13 101 13 [1,3,12,9,8,0,6,10,0,11,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step273520 : Forces 13 101 13 [1,3,0,9,8,12,6,10,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step409617 : Forces 13 101 15 [1,3,0,9,8,0,6,10,12,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409618 : Forces 13 101 15 [1,3,14,9,8,0,6,10,12,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409619 : Forces 13 101 15 [1,3,0,9,8,14,6,10,12,11,2,5] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step360318 : Forces 13 101 14 [1,3,0,9,8,0,6,10,12,11,2,5] [] Required := by
  refine splitGap ?_ step409617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409618⟩, True.intro⟩, True.intro⟩, step409619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273521 : Forces 13 101 13 [1,3,0,9,8,0,6,10,12,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360318
  decide +kernel

theorem step185351 : Forces 13 101 12 [1,3,0,9,8,0,6,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step273518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273519⟩, True.intro⟩, True.intro⟩, step273520⟩, True.intro⟩, True.intro⟩, step273521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116326 : Forces 13 101 11 [1,3,0,9,8,0,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step185347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185348⟩, True.intro⟩, True.intro⟩, step185349⟩, True.intro⟩, True.intro⟩, step185350⟩, step185351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185352 : Forces 13 101 12 [1,3,0,9,8,0,6,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step185353 : Forces 13 101 12 [1,3,11,9,8,0,6,0,10,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(833,p 0x4a10)] ?_
  decide +kernel

theorem step185354 : Forces 13 101 12 [1,3,0,9,8,11,6,0,10,0,2,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step185355 : Forces 13 101 12 [1,3,0,9,8,0,6,11,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step273522 : Forces 13 101 13 [1,3,0,9,8,0,6,0,10,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step273523 : Forces 13 101 13 [1,3,12,9,8,0,6,0,10,11,2,5] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step273524 : Forces 13 101 13 [1,3,0,9,8,12,6,0,10,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step273525 : Forces 13 101 13 [1,3,0,9,8,0,6,12,10,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step185356 : Forces 13 101 12 [1,3,0,9,8,0,6,0,10,11,2,5] [] Required := by
  refine splitGap ?_ step273522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273523⟩, True.intro⟩, True.intro⟩, step273524⟩, True.intro⟩, step273525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116327 : Forces 13 101 11 [1,3,0,9,8,0,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step185352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185353⟩, True.intro⟩, True.intro⟩, step185354⟩, True.intro⟩, step185355⟩, True.intro⟩, step185356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116328 : Forces 13 101 11 [1,3,0,9,8,0,6,0,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step62861 : Forces 13 101 10 [1,3,0,9,8,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116324⟩, True.intro⟩, True.intro⟩, step116325⟩, True.intro⟩, step116326⟩, step116327⟩, step116328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116329 : Forces 13 101 11 [1,3,0,0,8,9,6,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step116330 : Forces 13 101 11 [1,3,10,0,8,9,6,0,0,0,2,5] [] Required := by
  refine priced 10002 [(435,p 0x195d3250710830841478a41852082902),(1739,p 0x5d344841c2108),(2174,p 0x174c84202108),(1739,p 0x4c84202108)] ?_
  decide +kernel

theorem step185357 : Forces 13 101 12 [1,3,0,10,8,9,6,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step185358 : Forces 13 101 12 [1,3,11,10,8,9,6,0,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step185359 : Forces 13 101 12 [1,3,0,10,8,9,6,11,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step273526 : Forces 13 101 13 [1,3,0,10,8,9,6,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273527 : Forces 13 101 13 [1,3,12,10,8,9,6,0,11,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step273528 : Forces 13 101 13 [1,3,0,10,8,9,6,12,11,0,2,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step273529 : Forces 13 101 13 [1,3,0,10,8,9,6,0,11,12,2,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step185360 : Forces 13 101 12 [1,3,0,10,8,9,6,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step273526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273528⟩, True.intro⟩, step273529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185361 : Forces 13 101 12 [1,3,0,10,8,9,6,0,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116331 : Forces 13 101 11 [1,3,0,10,8,9,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step185357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185359⟩, step185360⟩, step185361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185362 : Forces 13 101 12 [1,3,0,0,8,9,6,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step185363 : Forces 13 101 12 [1,3,11,0,8,9,6,10,0,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step273530 : Forces 13 101 13 [1,3,0,11,8,9,6,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273531 : Forces 13 101 13 [1,3,12,11,8,9,6,10,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step273532 : Forces 13 101 13 [1,3,0,11,8,9,6,10,12,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273533 : Forces 13 101 13 [1,3,0,11,8,9,6,10,0,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185364 : Forces 13 101 12 [1,3,0,11,8,9,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step273530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273532⟩, step273533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273534 : Forces 13 101 13 [1,3,0,0,8,9,6,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273535 : Forces 13 101 13 [1,3,12,0,8,9,6,10,11,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step360319 : Forces 13 101 14 [1,3,0,12,8,9,6,10,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360320 : Forces 13 101 14 [1,3,13,12,8,9,6,10,11,0,2,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step360321 : Forces 13 101 14 [1,3,0,12,8,9,6,10,11,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step273536 : Forces 13 101 13 [1,3,0,12,8,9,6,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step360319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273537 : Forces 13 101 13 [1,3,0,0,8,9,6,10,11,12,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step185365 : Forces 13 101 12 [1,3,0,0,8,9,6,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step273534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273535⟩, step273536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273538 : Forces 13 101 13 [1,3,0,0,8,9,6,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step273539 : Forces 13 101 13 [1,3,12,0,8,9,6,10,0,11,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step409620 : Forces 13 101 15 [1,3,0,12,8,9,6,10,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409621 : Forces 13 101 15 [1,3,14,12,8,9,6,10,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409622 : Forces 13 101 15 [1,3,0,12,8,9,6,10,14,11,2,5] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step360322 : Forces 13 101 14 [1,3,0,12,8,9,6,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step409620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273540 : Forces 13 101 13 [1,3,0,12,8,9,6,10,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360322
  decide +kernel

theorem step273541 : Forces 13 101 13 [1,3,0,0,8,9,6,10,12,11,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step185366 : Forces 13 101 12 [1,3,0,0,8,9,6,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step273538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273539⟩, step273540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116332 : Forces 13 101 11 [1,3,0,0,8,9,6,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step185362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185363⟩, step185364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185365⟩, step185366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185367 : Forces 13 101 12 [1,3,0,0,8,9,6,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step185368 : Forces 13 101 12 [1,3,11,0,8,9,6,0,10,0,2,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step273542 : Forces 13 101 13 [1,3,0,11,8,9,6,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273543 : Forces 13 101 13 [1,3,12,11,8,9,6,0,10,0,2,5] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step273544 : Forces 13 101 13 [1,3,0,11,8,9,6,12,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step273545 : Forces 13 101 13 [1,3,0,11,8,9,6,0,10,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185369 : Forces 13 101 12 [1,3,0,11,8,9,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step273542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273544⟩, True.intro⟩, step273545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185370 : Forces 13 101 12 [1,3,0,0,8,9,6,11,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step185371 : Forces 13 101 12 [1,3,0,0,8,9,6,0,10,11,2,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step116333 : Forces 13 101 11 [1,3,0,0,8,9,6,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step185367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185368⟩, step185369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185370⟩, True.intro⟩, step185371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116334 : Forces 13 101 11 [1,3,0,0,8,9,6,0,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step62862 : Forces 13 101 10 [1,3,0,0,8,9,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step116329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116330⟩, step116331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116332⟩, step116333⟩, step116334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116335 : Forces 13 101 11 [1,3,0,0,8,0,6,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step185372 : Forces 13 101 12 [1,3,10,0,8,0,6,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step185373 : Forces 13 101 12 [1,3,10,11,8,0,6,9,0,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step185374 : Forces 13 101 12 [1,3,10,0,8,11,6,9,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x5c94a42108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step273546 : Forces 13 101 13 [1,3,10,0,8,0,6,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step273547 : Forces 13 101 13 [1,3,10,12,8,0,6,9,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step273548 : Forces 13 101 13 [1,3,10,0,8,12,6,9,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step273549 : Forces 13 101 13 [1,3,10,0,8,0,6,9,11,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step185375 : Forces 13 101 12 [1,3,10,0,8,0,6,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step273546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273547⟩, True.intro⟩, step273548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185376 : Forces 13 101 12 [1,3,10,0,8,0,6,9,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116336 : Forces 13 101 11 [1,3,10,0,8,0,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step185372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185373⟩, True.intro⟩, step185374⟩, True.intro⟩, True.intro⟩, step185375⟩, step185376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185377 : Forces 13 101 12 [1,3,0,10,8,0,6,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step185378 : Forces 13 101 12 [1,3,11,10,8,0,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step273550 : Forces 13 101 13 [1,3,0,10,8,11,6,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273551 : Forces 13 101 13 [1,3,12,10,8,11,6,9,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step360323 : Forces 13 101 14 [1,3,0,10,8,11,6,9,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360324 : Forces 13 101 14 [1,3,13,10,8,11,6,9,12,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step360325 : Forces 13 101 14 [1,3,0,10,8,11,6,9,12,13,2,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step273552 : Forces 13 101 13 [1,3,0,10,8,11,6,9,12,0,2,5] [] Required := by
  refine splitGap ?_ step360323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273553 : Forces 13 101 13 [1,3,0,10,8,11,6,9,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185379 : Forces 13 101 12 [1,3,0,10,8,11,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step273550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273552⟩, step273553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273554 : Forces 13 101 13 [1,3,0,10,8,0,6,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step273555 : Forces 13 101 13 [1,3,12,10,8,0,6,9,11,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step273556 : Forces 13 101 13 [1,3,0,10,8,12,6,9,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step273557 : Forces 13 101 13 [1,3,0,10,8,0,6,9,11,12,2,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step185380 : Forces 13 101 12 [1,3,0,10,8,0,6,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step273554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273555⟩, True.intro⟩, True.intro⟩, step273556⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185381 : Forces 13 101 12 [1,3,0,10,8,0,6,9,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116337 : Forces 13 101 11 [1,3,0,10,8,0,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step185377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185378⟩, True.intro⟩, True.intro⟩, step185379⟩, True.intro⟩, True.intro⟩, step185380⟩, step185381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185382 : Forces 13 101 12 [1,3,0,0,8,10,6,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step185383 : Forces 13 101 12 [1,3,11,0,8,10,6,9,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step273558 : Forces 13 101 13 [1,3,0,11,8,10,6,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step273559 : Forces 13 101 13 [1,3,12,11,8,10,6,9,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step360326 : Forces 13 101 14 [1,3,0,11,8,10,6,9,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360327 : Forces 13 101 14 [1,3,13,11,8,10,6,9,12,0,2,5] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step360328 : Forces 13 101 14 [1,3,0,11,8,10,6,9,12,13,2,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step273560 : Forces 13 101 13 [1,3,0,11,8,10,6,9,12,0,2,5] [] Required := by
  refine splitGap ?_ step360326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273561 : Forces 13 101 13 [1,3,0,11,8,10,6,9,0,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185384 : Forces 13 101 12 [1,3,0,11,8,10,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step273558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273560⟩, step273561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273562 : Forces 13 101 13 [1,3,0,0,8,10,6,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273563 : Forces 13 101 13 [1,3,12,0,8,10,6,9,11,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step273564 : Forces 13 101 13 [1,3,0,12,8,10,6,9,11,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step273565 : Forces 13 101 13 [1,3,0,0,8,10,6,9,11,12,2,5] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step185385 : Forces 13 101 12 [1,3,0,0,8,10,6,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step273562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273563⟩, step273564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185386 : Forces 13 101 12 [1,3,0,0,8,10,6,9,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116338 : Forces 13 101 11 [1,3,0,0,8,10,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step185382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185383⟩, step185384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185385⟩, step185386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185387 : Forces 13 101 12 [1,3,0,0,8,0,6,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step185388 : Forces 13 101 12 [1,3,11,0,8,0,6,9,10,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step185389 : Forces 13 101 12 [1,3,0,11,8,0,6,9,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step185390 : Forces 13 101 12 [1,3,0,0,8,11,6,9,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step185391 : Forces 13 101 12 [1,3,0,0,8,0,6,9,10,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step116339 : Forces 13 101 11 [1,3,0,0,8,0,6,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step185387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185388⟩, step185389⟩, True.intro⟩, step185390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185391⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185392 : Forces 13 101 12 [1,3,0,0,8,0,6,9,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step185393 : Forces 13 101 12 [1,3,11,0,8,0,6,9,0,10,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step360329 : Forces 13 101 14 [1,3,0,11,8,0,6,9,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step360330 : Forces 13 101 14 [1,3,13,11,8,0,6,9,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step360331 : Forces 13 101 14 [1,3,0,11,8,13,6,9,0,10,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step409623 : Forces 13 101 15 [1,3,0,11,8,0,6,9,13,10,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409624 : Forces 13 101 15 [1,3,14,11,8,0,6,9,13,10,2,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step409625 : Forces 13 101 15 [1,3,0,11,8,14,6,9,13,10,2,5] [] Required := by
  refine collision 3 7 7 12 39 ?_
  decide +kernel

theorem step360332 : Forces 13 101 14 [1,3,0,11,8,0,6,9,13,10,2,5] [] Required := by
  refine splitGap ?_ step409623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409624⟩, True.intro⟩, True.intro⟩, step409625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273566 : Forces 13 101 13 [1,3,0,11,8,0,6,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step360329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360330⟩, True.intro⟩, True.intro⟩, step360331⟩, True.intro⟩, True.intro⟩, step360332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185394 : Forces 13 101 12 [1,3,0,11,8,0,6,9,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step273566
  decide +kernel

theorem step185395 : Forces 13 101 12 [1,3,0,0,8,11,6,9,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step185396 : Forces 13 101 12 [1,3,0,0,8,0,6,9,11,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step116340 : Forces 13 101 11 [1,3,0,0,8,0,6,9,0,10,2,5] [] Required := by
  refine splitGap ?_ step185392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185393⟩, step185394⟩, True.intro⟩, step185395⟩, True.intro⟩, True.intro⟩, step185396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62863 : Forces 13 101 10 [1,3,0,0,8,0,6,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step116335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116336⟩, step116337⟩, True.intro⟩, step116338⟩, True.intro⟩, True.intro⟩, step116339⟩, step116340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116341 : Forces 13 101 11 [1,3,0,0,8,0,6,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step185397 : Forces 13 101 12 [1,3,10,0,8,0,6,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step185398 : Forces 13 101 12 [1,3,10,11,8,0,6,0,9,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(833,p 0x4a10)] ?_
  decide +kernel

theorem step273567 : Forces 13 101 13 [1,3,10,0,8,11,6,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step273568 : Forces 13 101 13 [1,3,10,12,8,11,6,0,9,0,2,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step434622 : Forces 13 101 16 [1,3,10,0,8,11,6,12,9,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434623 : Forces 13 101 16 [1,3,10,15,8,11,6,12,9,0,2,5] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step434624 : Forces 13 101 16 [1,3,10,0,8,11,6,12,9,15,2,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step409626 : Forces 13 101 15 [1,3,10,0,8,11,6,12,9,0,2,5] [] Required := by
  refine splitGap ?_ step434622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360333 : Forces 13 101 14 [1,3,10,0,8,11,6,12,9,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409626
  decide +kernel

theorem step273569 : Forces 13 101 13 [1,3,10,0,8,11,6,12,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360333
  decide +kernel

theorem step273570 : Forces 13 101 13 [1,3,10,0,8,11,6,0,9,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185399 : Forces 13 101 12 [1,3,10,0,8,11,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step273567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273569⟩, True.intro⟩, step273570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273571 : Forces 13 101 13 [1,3,10,0,8,0,6,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step273572 : Forces 13 101 13 [1,3,10,12,8,0,6,11,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step273573 : Forces 13 101 13 [1,3,10,0,8,12,6,11,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step273574 : Forces 13 101 13 [1,3,10,0,8,0,6,11,9,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step185400 : Forces 13 101 12 [1,3,10,0,8,0,6,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step273571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273572⟩, True.intro⟩, step273573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185401 : Forces 13 101 12 [1,3,10,0,8,0,6,0,9,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116342 : Forces 13 101 11 [1,3,10,0,8,0,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step185397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185398⟩, True.intro⟩, step185399⟩, True.intro⟩, step185400⟩, True.intro⟩, step185401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185402 : Forces 13 101 12 [1,3,0,10,8,0,6,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step185403 : Forces 13 101 12 [1,3,11,10,8,0,6,0,9,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e4473143188),(833,p 0x4a10)] ?_
  decide +kernel

theorem step273575 : Forces 13 101 13 [1,3,0,10,8,11,6,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273576 : Forces 13 101 13 [1,3,12,10,8,11,6,0,9,0,2,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step273577 : Forces 13 101 13 [1,3,0,10,8,11,6,12,9,0,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step273578 : Forces 13 101 13 [1,3,0,10,8,11,6,0,9,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185404 : Forces 13 101 12 [1,3,0,10,8,11,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step273575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273577⟩, True.intro⟩, step273578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273579 : Forces 13 101 13 [1,3,0,10,8,0,6,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step273580 : Forces 13 101 13 [1,3,12,10,8,0,6,11,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step273581 : Forces 13 101 13 [1,3,0,10,8,12,6,11,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step273582 : Forces 13 101 13 [1,3,0,10,8,0,6,11,9,12,2,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step185405 : Forces 13 101 12 [1,3,0,10,8,0,6,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step273579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273580⟩, True.intro⟩, True.intro⟩, step273581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185406 : Forces 13 101 12 [1,3,0,10,8,0,6,0,9,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step116343 : Forces 13 101 11 [1,3,0,10,8,0,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step185402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185403⟩, True.intro⟩, True.intro⟩, step185404⟩, True.intro⟩, step185405⟩, True.intro⟩, step185406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185407 : Forces 13 101 12 [1,3,0,0,8,10,6,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step273583 : Forces 13 101 13 [1,3,11,0,8,10,6,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step273584 : Forces 13 101 13 [1,3,11,12,8,10,6,0,9,0,2,5] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step273585 : Forces 13 101 13 [1,3,11,0,8,10,6,12,9,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step273586 : Forces 13 101 13 [1,3,11,0,8,10,6,0,9,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step185408 : Forces 13 101 12 [1,3,11,0,8,10,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step273583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273585⟩, True.intro⟩, step273586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273587 : Forces 13 101 13 [1,3,0,11,8,10,6,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step273588 : Forces 13 101 13 [1,3,12,11,8,10,6,0,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step273589 : Forces 13 101 13 [1,3,0,11,8,10,6,12,9,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step273590 : Forces 13 101 13 [1,3,0,11,8,10,6,0,9,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185409 : Forces 13 101 12 [1,3,0,11,8,10,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step273587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273589⟩, True.intro⟩, step273590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273591 : Forces 13 101 13 [1,3,0,0,8,10,6,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step273592 : Forces 13 101 13 [1,3,12,0,8,10,6,11,9,0,2,5] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step273593 : Forces 13 101 13 [1,3,0,12,8,10,6,11,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step273594 : Forces 13 101 13 [1,3,0,0,8,10,6,11,9,12,2,5] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step185410 : Forces 13 101 12 [1,3,0,0,8,10,6,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step273591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273592⟩, step273593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185411 : Forces 13 101 12 [1,3,0,0,8,10,6,0,9,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116344 : Forces 13 101 11 [1,3,0,0,8,10,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step185407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185408⟩, step185409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185410⟩, True.intro⟩, step185411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185412 : Forces 13 101 12 [1,3,0,0,8,0,6,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step273595 : Forces 13 101 13 [1,3,11,0,8,0,6,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step360334 : Forces 13 101 14 [1,3,11,12,8,0,6,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step360335 : Forces 13 101 14 [1,3,11,12,8,13,6,10,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step360336 : Forces 13 101 14 [1,3,11,12,8,0,6,10,9,13,2,5] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step273596 : Forces 13 101 13 [1,3,11,12,8,0,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step360334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360337 : Forces 13 101 14 [1,3,11,0,8,12,6,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360338 : Forces 13 101 14 [1,3,11,13,8,12,6,10,9,0,2,5] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step360339 : Forces 13 101 14 [1,3,11,0,8,12,6,10,9,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step273597 : Forces 13 101 13 [1,3,11,0,8,12,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step360337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273598 : Forces 13 101 13 [1,3,11,0,8,0,6,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step185413 : Forces 13 101 12 [1,3,11,0,8,0,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step273595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step273596⟩, True.intro⟩, step273597⟩, True.intro⟩, True.intro⟩, True.intro⟩, step273598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185414 : Forces 13 101 12 [1,3,0,11,8,0,6,10,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step185415 : Forces 13 101 12 [1,3,0,0,8,11,6,10,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step185416 : Forces 13 101 12 [1,3,0,0,8,0,6,10,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step116345 : Forces 13 101 11 [1,3,0,0,8,0,6,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step185412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185413⟩, step185414⟩, True.intro⟩, step185415⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185417 : Forces 13 101 12 [1,3,0,0,8,0,6,0,9,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step185418 : Forces 13 101 12 [1,3,11,0,8,0,6,0,9,10,2,5] [] Required := by
  refine priced 3 [(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step185419 : Forces 13 101 12 [1,3,0,11,8,0,6,0,9,10,2,5] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step185420 : Forces 13 101 12 [1,3,0,0,8,11,6,0,9,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step185421 : Forces 13 101 12 [1,3,0,0,8,0,6,11,9,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step116346 : Forces 13 101 11 [1,3,0,0,8,0,6,0,9,10,2,5] [] Required := by
  refine splitGap ?_ step185417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185418⟩, step185419⟩, True.intro⟩, step185420⟩, True.intro⟩, step185421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62864 : Forces 13 101 10 [1,3,0,0,8,0,6,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step116341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116342⟩, step116343⟩, True.intro⟩, step116344⟩, True.intro⟩, step116345⟩, True.intro⟩, step116346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116347 : Forces 13 101 11 [1,3,0,0,8,0,6,0,0,9,2,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step116348 : Forces 13 101 11 [1,3,10,0,8,0,6,0,0,9,2,5] [] Required := by
  refine priced 1 [(1,p 0x99084063182108)] ?_
  decide +kernel

theorem step273599 : Forces 13 101 13 [1,3,0,10,8,0,6,0,0,9,2,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step273600 : Forces 13 101 13 [1,3,12,10,8,0,6,0,0,9,2,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step273601 : Forces 13 101 13 [1,3,0,10,8,12,6,0,0,9,2,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step273602 : Forces 13 101 13 [1,3,0,10,8,0,6,12,0,9,2,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step360340 : Forces 13 101 14 [1,3,0,10,8,0,6,0,12,9,2,5] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step360341 : Forces 13 101 14 [1,3,13,10,8,0,6,0,12,9,2,5] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step360342 : Forces 13 101 14 [1,3,0,10,8,13,6,0,12,9,2,5] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step409627 : Forces 13 101 15 [1,3,0,10,8,0,6,13,12,9,2,5] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step409628 : Forces 13 101 15 [1,3,14,10,8,0,6,13,12,9,2,5] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step409629 : Forces 13 101 15 [1,3,0,10,8,14,6,13,12,9,2,5] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step360343 : Forces 13 101 14 [1,3,0,10,8,0,6,13,12,9,2,5] [] Required := by
  refine splitGap ?_ step409627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409628⟩, True.intro⟩, True.intro⟩, step409629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step273603 : Forces 13 101 13 [1,3,0,10,8,0,6,0,12,9,2,5] [] Required := by
  refine splitGap ?_ step360340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360341⟩, True.intro⟩, True.intro⟩, step360342⟩, True.intro⟩, step360343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185422 : Forces 13 101 12 [1,3,0,10,8,0,6,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step273599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step273600⟩, True.intro⟩, True.intro⟩, step273601⟩, True.intro⟩, step273602⟩, step273603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116349 : Forces 13 101 11 [1,3,0,10,8,0,6,0,0,9,2,5] [] Required := by
  refine advance 9 11 ?_ step185422
  decide +kernel

theorem step116350 : Forces 13 101 11 [1,3,0,0,8,10,6,0,0,9,2,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step116351 : Forces 13 101 11 [1,3,0,0,8,0,6,10,0,9,2,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step116352 : Forces 13 101 11 [1,3,0,0,8,0,6,0,10,9,2,5] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step62865 : Forces 13 101 10 [1,3,0,0,8,0,6,0,0,9,2,5] [] Required := by
  refine splitGap ?_ step116347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116348⟩, step116349⟩, True.intro⟩, step116350⟩, True.intro⟩, step116351⟩, step116352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29519 : Forces 13 101 9 [1,3,0,0,8,0,6,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step62859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62860⟩, step62861⟩, True.intro⟩, step62862⟩, True.intro⟩, step62863⟩, step62864⟩, step62865⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
