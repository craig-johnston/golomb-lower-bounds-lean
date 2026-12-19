import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9596 : Forces 14 118 9 [1,0,0,0,0,0,3,0,5,0,7,4,2] [8] Required := by
  refine priced 58 [(4,p 0xd9aa49729072689e6962882),(2,p 0xd94a49525072279a4922082),(2,p 0x14a51321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step35345 : Forces 14 118 11 [1,8,0,0,0,0,3,0,5,0,7,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step35346 : Forces 14 118 11 [1,8,10,0,0,0,3,0,5,0,7,4,2] [] Required := by
  refine priced 10001 [(909,p 0x3662924c941c89e58a41842082102),(909,p 0xb94a49325071e7962106),(455,p 0xa94a49325071e6962106),(454,p 0x6962108)] ?_
  decide +kernel

theorem step35347 : Forces 14 118 11 [1,8,0,10,0,0,3,0,5,0,7,4,2] [] Required := by
  refine priced 10 [(1,p 0x366a9254a41c99e39482c418820c2),(2,p 0x421034529418c6),(1,p 0x529418c6)] ?_
  decide +kernel

theorem step35348 : Forces 14 118 11 [1,8,0,0,10,0,3,0,5,0,7,4,2] [] Required := by
  refine priced 13 [(1,p 0x366a9254a41c990628f2c518828c2),(1,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step35349 : Forces 14 118 11 [1,8,0,0,0,10,3,0,5,0,7,4,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step35350 : Forces 14 118 11 [1,8,0,0,0,0,3,10,5,0,7,4,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step35351 : Forces 14 118 11 [1,8,0,0,0,0,3,0,5,10,7,4,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step18708 : Forces 14 118 10 [1,8,0,0,0,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step35345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35346⟩, step35347⟩, step35348⟩, step35349⟩, True.intro⟩, step35350⟩, True.intro⟩, step35351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9597 : Forces 14 118 9 [1,8,0,0,0,0,3,0,5,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step18708
  decide +kernel

theorem step9598 : Forces 14 118 9 [1,0,8,0,0,0,3,0,5,0,7,4,2] [] Required := by
  refine priced 10000 [(248,p 0x6cd524b9483934cf1c83162882),(32,p 0x6cd524a9283913cb1483122082),(745,p 0x6cb52499283913cb1483122082),(683,p 0x5ca524992838f3cb10830e1882),(155,p 0x5ca524992838f2c910830e1882)] ?_
  decide +kernel

theorem step9599 : Forces 14 118 9 [1,0,0,8,0,0,3,0,5,0,7,4,2] [] Required := by
  refine priced 10002 [(323,p 0x6cd524b9483934472906962882),(161,p 0x6cd524b9483933c72905962882),(242,p 0x6cd524a9483933c72905922082),(242,p 0x6cd52499283933c72905922082),(161,p 0x54a524992838f2c529048e1882),(1290,p 0x421034529438a1082)] ?_
  decide +kernel

theorem step9600 : Forces 14 118 9 [1,0,0,0,8,0,3,0,5,0,7,4,2] [] Required := by
  refine priced 10002 [(435,p 0x6cd524b94839324c51e5962882),(435,p 0x6cd524a92839320c51e5962882),(434,p 0x5ca524992838f1cc51648e1882),(435,p 0x38a1082)] ?_
  decide +kernel

theorem step9601 : Forces 14 118 9 [1,0,0,0,0,8,3,0,5,0,7,4,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step9602 : Forces 14 118 9 [1,0,0,0,0,0,3,8,5,0,7,4,2] [] Required := by
  refine collision 7 9 10 13 13 ?_
  decide +kernel

theorem step9603 : Forces 14 118 9 [1,0,0,0,0,0,3,0,5,8,7,4,2] [] Required := by
  refine collision 8 10 10 13 13 ?_
  decide +kernel

theorem step4054 : Forces 14 118 8 [1,0,0,0,0,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step9596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9597⟩, step9598⟩, step9599⟩, step9600⟩, step9601⟩, True.intro⟩, step9602⟩, True.intro⟩, step9603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4055 : Forces 14 118 8 [1,0,0,0,0,0,3,0,0,5,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d729072689e6962882),(2,p 0x366ad455525072279a4922082),(2,p 0x6ad64d321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step18709 : Forces 14 118 10 [1,7,0,0,0,0,3,0,0,5,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f34518828c2),(2,p 0x1b356a2aa9283913cd24418820c2),(2,p 0x356b26990838f3491c318818c2)] ?_
  decide +kernel

theorem step35352 : Forces 14 118 11 [1,7,9,0,0,0,3,0,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step35353 : Forces 14 118 11 [1,7,9,10,0,0,3,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0x6cd5a8daa520e4d11ca40a51852882942),(294,p 0x6cd5a8baa520e44f1ca40a51852882942),(883,p 0x1b356a2aa9283913c52902946),(588,p 0x94a4318c)] ?_
  decide +kernel

theorem step67216 : Forces 14 118 12 [1,7,9,0,10,0,3,0,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step67217 : Forces 14 118 12 [1,7,9,11,10,0,3,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step113755 : Forces 14 118 13 [1,7,9,0,10,11,3,0,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step113756 : Forces 14 118 13 [1,7,9,12,10,11,3,0,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step113757 : Forces 14 118 13 [1,7,9,0,10,11,3,12,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c68a41842082102),(1,p 0x6cd5a8a94940a49c58a41842082102)] ?_
  decide +kernel

theorem step113758 : Forces 14 118 13 [1,7,9,0,10,11,3,0,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step113759 : Forces 14 118 13 [1,7,9,0,10,11,3,0,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step67218 : Forces 14 118 12 [1,7,9,0,10,11,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step113755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113757⟩, step113758⟩, True.intro⟩, step113759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67219 : Forces 14 118 12 [1,7,9,0,10,0,3,11,0,5,0,4,2] [] Required := by
  refine priced 10001 [(488,p 0x366ad45ca4a0524e4c831478a41852082902),(732,p 0x366ad45ca4a0524e44831458a41842082102),(243,p 0xd9ab51525281293911cc5162106)] ?_
  decide +kernel

theorem step67220 : Forces 14 118 12 [1,7,9,0,10,0,3,0,11,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step67221 : Forces 14 118 12 [1,7,9,0,10,0,3,0,0,5,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step35354 : Forces 14 118 11 [1,7,9,0,10,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step67216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67217⟩, True.intro⟩, step67218⟩, True.intro⟩, step67219⟩, step67220⟩, True.intro⟩, step67221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67222 : Forces 14 118 12 [1,7,9,0,0,10,3,0,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step67223 : Forces 14 118 12 [1,7,9,11,0,10,3,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x366ad46d529071483111ca40c51852882942),(666,p 0x6cd5a8aa64a0e21061e2948)] ?_
  decide +kernel

theorem step113760 : Forces 14 118 13 [1,7,9,0,11,10,3,0,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step113761 : Forces 14 118 13 [1,7,9,12,11,10,3,0,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step113762 : Forces 14 118 13 [1,7,9,0,11,10,3,12,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c68a41842082102),(1,p 0x6cd5a8a94940a49c58a41842082102)] ?_
  decide +kernel

theorem step113763 : Forces 14 118 13 [1,7,9,0,11,10,3,0,12,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step113764 : Forces 14 118 13 [1,7,9,0,11,10,3,0,0,5,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step67224 : Forces 14 118 12 [1,7,9,0,11,10,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step113760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113762⟩, step113763⟩, True.intro⟩, step113764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67225 : Forces 14 118 12 [1,7,9,0,0,10,3,11,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262268a41842082102),(1,p 0x1b356a2a525025271e68841842082102)] ?_
  decide +kernel

theorem step67226 : Forces 14 118 12 [1,7,9,0,0,10,3,0,11,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step67227 : Forces 14 118 12 [1,7,9,0,0,10,3,0,0,5,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step35355 : Forces 14 118 11 [1,7,9,0,0,10,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step67222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67223⟩, step67224⟩, True.intro⟩, True.intro⟩, step67225⟩, step67226⟩, True.intro⟩, step67227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35356 : Forces 14 118 11 [1,7,9,0,0,0,3,10,0,5,0,4,2] [] Required := by
  refine priced 10001 [(233,p 0x6cd5a8b94940a49c8a278a41852082902),(232,p 0x6cd5a8a94940a49c8a258a41852082902),(930,p 0x6cd5a8a94940a49c8a258841842082102),(233,p 0x6cd5a8a94940a49c89e58841842082102)] ?_
  decide +kernel

theorem step35357 : Forces 14 118 11 [1,7,9,0,0,0,3,0,10,5,0,4,2] [] Required := by
  refine priced 10003 [(175,p 0x6cd5a86ad25ca41caa678c41852082902),(351,p 0x6cd5a86ad25ca41c9a278c41852082902),(176,p 0x6cd5a86ad254a41c9a278a41852082902),(351,p 0x6cd5a86ad254a41c99e68a41842082102),(175,p 0x1a294a)] ?_
  decide +kernel

theorem step35358 : Forces 14 118 11 [1,7,9,0,0,0,3,0,0,5,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step18710 : Forces 14 118 10 [1,7,9,0,0,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step35352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35353⟩, step35354⟩, step35355⟩, True.intro⟩, step35356⟩, step35357⟩, True.intro⟩, step35358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18711 : Forces 14 118 10 [1,7,0,9,0,0,3,0,0,5,0,4,2] [] Required := by
  refine priced 9998 [(270,p 0xd9ab51b54a41c9a239482c518828c2),(271,p 0xd9ab51754a41c99e39482c418820c2),(270,p 0xd9ab51754a41c89e39482c418820c2),(270,p 0xd9ab51754941c89e39482c418820c2),(270,p 0xd9ab51754941c89e31482c418820c2)] ?_
  decide +kernel

theorem step35359 : Forces 14 118 11 [1,7,0,0,9,0,3,0,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step67228 : Forces 14 118 12 [1,7,10,0,9,0,3,0,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step67229 : Forces 14 118 12 [1,7,10,11,9,0,3,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step113765 : Forces 14 118 13 [1,7,10,0,9,11,3,0,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step113766 : Forces 14 118 13 [1,7,10,12,9,11,3,0,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step113767 : Forces 14 118 13 [1,7,10,0,9,11,3,12,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c68a41842082102),(1,p 0x6cd5a8a94940a49c58a41842082102)] ?_
  decide +kernel

theorem step113768 : Forces 14 118 13 [1,7,10,0,9,11,3,0,12,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step113769 : Forces 14 118 13 [1,7,10,0,9,11,3,0,0,5,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step67230 : Forces 14 118 12 [1,7,10,0,9,11,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step113765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113767⟩, step113768⟩, True.intro⟩, step113769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67231 : Forces 14 118 12 [1,7,10,0,9,0,3,11,0,5,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e44831468a41842082102)] ?_
  decide +kernel

theorem step67232 : Forces 14 118 12 [1,7,10,0,9,0,3,0,11,5,0,4,2] [] Required := by
  refine priced 42 [(2,p 0x366ad435692a520e4c931478a41852082902),(2,p 0x366ad435692a520e4c831478a41852082902),(1,p 0x1b356a264a0e3c73142908)] ?_
  decide +kernel

theorem step67233 : Forces 14 118 12 [1,7,10,0,9,0,3,0,0,5,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step35360 : Forces 14 118 11 [1,7,10,0,9,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step67228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67229⟩, True.intro⟩, step67230⟩, True.intro⟩, step67231⟩, step67232⟩, True.intro⟩, step67233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35361 : Forces 14 118 11 [1,7,0,10,9,0,3,0,0,5,0,4,2] [] Required := by
  refine priced 10003 [(351,p 0x6cd5a8dae520e4c8314418834518828c2),(175,p 0x6cd5a8dae520e4c8314398834518828c2),(176,p 0x6cd5a8daa520e4c831439882c518828c2),(351,p 0x6cd5a8baa520e44831439882c518828c2)] ?_
  decide +kernel

theorem step35362 : Forces 14 118 11 [1,7,0,0,9,10,3,0,0,5,0,4,2] [] Required := by
  refine priced 9999 [(185,p 0x6cd5a8daa520e290610828f34518828c2),(278,p 0x6cd5a8daa520e290610828f2c518828c2),(185,p 0x6cd5a8daa520e250610828f2c518828c2),(278,p 0x6cd5a8baa520e210610828f2c418820c2),(370,p 0x366ad4553210710830b24318818c2)] ?_
  decide +kernel

theorem step35363 : Forces 14 118 11 [1,7,0,0,9,0,3,10,0,5,0,4,2] [] Required := by
  refine priced 10002 [(238,p 0x6cd5a8d96940a49c990628f2c518828c2),(119,p 0x6cd5a8d96940a49c890628d2c518828c2),(833,p 0x6cd5a8a94940a49c890628d2c418820c2),(239,p 0x6cd5a8a94940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step35364 : Forces 14 118 11 [1,7,0,0,9,0,3,0,10,5,0,4,2] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad254a41c990628f2c518828c2),(370,p 0x6cd5a86ad254a41c990628d2c418820c2),(370,p 0x631818c6)] ?_
  decide +kernel

theorem step35365 : Forces 14 118 11 [1,7,0,0,9,0,3,0,0,5,10,4,2] [] Required := by
  refine priced 13 [(1,p 0x1b54a41c890628f2c518828c2),(1,p 0x154c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step18712 : Forces 14 118 10 [1,7,0,0,9,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step35359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35360⟩, step35361⟩, True.intro⟩, step35362⟩, True.intro⟩, step35363⟩, step35364⟩, True.intro⟩, step35365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35366 : Forces 14 118 11 [1,7,0,0,0,9,3,0,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step67234 : Forces 14 118 12 [1,7,10,0,0,9,3,0,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step67235 : Forces 14 118 12 [1,7,10,11,0,9,3,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x366ad46d529071483111ca40c51852882942),(666,p 0x6cd5a8aa64a0e21061e2948)] ?_
  decide +kernel

theorem step67236 : Forces 14 118 12 [1,7,10,0,11,9,3,0,0,5,0,4,2] [] Required := by
  refine priced 9999 [(769,p 0x366ad46d5290714830841478c41852082902),(513,p 0x6cd5a8aa6420e2106162106),(256,p 0x4210)] ?_
  decide +kernel

theorem step67237 : Forces 14 118 12 [1,7,10,0,0,9,3,11,0,5,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262268a41842082102),(1,p 0x1b356a2a525025271e68841842082102)] ?_
  decide +kernel

theorem step67238 : Forces 14 118 12 [1,7,10,0,0,9,3,0,11,5,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad435692a520e29062278c41852082902),(527,p 0x366ad435692a520e25062278a41842082102),(526,p 0x5ad6)] ?_
  decide +kernel

theorem step67239 : Forces 14 118 12 [1,7,10,0,0,9,3,0,0,5,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step35367 : Forces 14 118 11 [1,7,10,0,0,9,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step67234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67235⟩, step67236⟩, True.intro⟩, True.intro⟩, step67237⟩, step67238⟩, True.intro⟩, step67239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35368 : Forces 14 118 11 [1,7,0,10,0,9,3,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(448,p 0x6cd5a8daa520e290622394834518828c2),(149,p 0x6cd5a8baa520e21062239482c418820c2),(149,p 0x6cd5a8baa4a0e21061e394824418820c2),(299,p 0x6cd5a8baa4a0e21061e314824418820c2),(149,p 0x6cd5a8aaa4a0e21061e314824418820c2),(149,p 0x6cd5a8aa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step35369 : Forces 14 118 11 [1,7,0,0,10,9,3,0,0,5,0,4,2] [] Required := by
  refine priced 9999 [(185,p 0x6cd5a8daa520e290610828f34518828c2),(278,p 0x6cd5a8daa520e290610828f2c518828c2),(185,p 0x6cd5a8daa520e250610828f2c518828c2),(278,p 0x6cd5a8baa520e210610828f2c418820c2),(370,p 0x366ad4553210710830b24318818c2)] ?_
  decide +kernel

theorem step35370 : Forces 14 118 11 [1,7,0,0,0,9,3,10,0,5,0,4,2] [] Required := by
  refine priced 10001 [(698,p 0x6cd5a8b94940a49c4a4c44f2c418820c2),(697,p 0x366ad454a4a04a4e3cd24418820c2),(233,p 0x365ad45494a04a4e3c91c318818c2),(232,p 0x529418c6)] ?_
  decide +kernel

theorem step35371 : Forces 14 118 11 [1,7,0,0,0,9,3,0,10,5,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c520c4cf34518828c2),(741,p 0x6cd5a86ad254a41c4a0c3cf2c418820c2),(370,p 0x529418c6),(741,p 0x18c6)] ?_
  decide +kernel

theorem step35372 : Forces 14 118 11 [1,7,0,0,0,9,3,0,0,5,10,4,2] [] Required := by
  refine priced 10001 [(550,p 0x1b54941c4a0c44f24418820c2),(240,p 0x1754941c420c3cd24418820c2),(413,p 0x1554941c420c3cd24418820c2),(172,p 0x154c841c420c3cd24418820c2),(68,p 0x1544841c420c3cd24418820c2),(172,p 0x1544841c420c3cd1c318818c2),(275,p 0x2a42103c91c318818c2)] ?_
  decide +kernel

theorem step18713 : Forces 14 118 10 [1,7,0,0,0,9,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step35366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35367⟩, step35368⟩, step35369⟩, True.intro⟩, True.intro⟩, step35370⟩, step35371⟩, True.intro⟩, step35372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18714 : Forces 14 118 10 [1,7,0,0,0,0,3,9,0,5,0,4,2] [] Required := by
  refine priced 10003 [(476,p 0xd9ab51b292814939144f2c418820c2),(238,p 0xd9ab515292814939144f2c418820c2),(715,p 0xd9ab515292814939144b2c418820c2)] ?_
  decide +kernel

theorem step18715 : Forces 14 118 10 [1,7,0,0,0,0,3,0,9,5,0,4,2] [] Required := by
  refine priced 10000 [(889,p 0xd9ab50d5a4a94839344f2c518828c2),(111,p 0xd9ab50d5a4a9483933cb24418820c2),(111,p 0xd9ab50b5a4a9483933cb24418820c2),(222,p 0x5ad621081e294a1c318818c2)] ?_
  decide +kernel

theorem step18716 : Forces 14 118 10 [1,7,0,0,0,0,3,0,0,5,9,4,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839344f2c518828c2),(357,p 0x2a99283913cb24418820c2),(358,p 0x2a99283913cb24318818c2)] ?_
  decide +kernel

theorem step9604 : Forces 14 118 9 [1,7,0,0,0,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step18709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18710⟩, step18711⟩, step18712⟩, step18713⟩, True.intro⟩, step18714⟩, step18715⟩, True.intro⟩, step18716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4056 : Forces 14 118 8 [1,7,0,0,0,0,3,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step9604
  decide +kernel

theorem step9605 : Forces 14 118 9 [1,0,7,0,0,0,3,0,0,5,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839344f1883162882),(2,p 0x1b356a2aa9283913cd1083122082),(2,p 0xd5ac9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step35373 : Forces 14 118 11 [1,8,7,0,0,0,3,0,0,5,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step35374 : Forces 14 118 11 [1,8,7,10,0,0,3,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(294,p 0x6cd5a8daa520e4d11ca40a51852882942),(294,p 0x6cd5a8baa520e44f1ca40a51852882942),(883,p 0x1b356a2aa9283913c52902946),(588,p 0x94a4318c)] ?_
  decide +kernel

theorem step67240 : Forces 14 118 12 [1,8,7,0,10,0,3,0,0,5,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step67241 : Forces 14 118 12 [1,8,7,11,10,0,3,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step113770 : Forces 14 118 13 [1,8,7,0,10,11,3,0,0,5,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step113771 : Forces 14 118 13 [1,8,7,12,10,11,3,0,0,5,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step113772 : Forces 14 118 13 [1,8,7,0,10,11,3,12,0,5,0,4,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step113773 : Forces 14 118 13 [1,8,7,0,10,11,3,0,12,5,0,4,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab495290712830841478c41852082902),(555,p 0x1b356a1ab495290712830841468a41842082102)] ?_
  decide +kernel

theorem step113774 : Forces 14 118 13 [1,8,7,0,10,11,3,0,0,5,12,4,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step67242 : Forces 14 118 12 [1,8,7,0,10,11,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step113770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113772⟩, step113773⟩, True.intro⟩, step113774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67243 : Forces 14 118 12 [1,8,7,0,10,0,3,11,0,5,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e44831468a41842082102)] ?_
  decide +kernel

theorem step67244 : Forces 14 118 12 [1,8,7,0,10,0,3,0,11,5,0,4,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step67245 : Forces 14 118 12 [1,8,7,0,10,0,3,0,0,5,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step35375 : Forces 14 118 11 [1,8,7,0,10,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step67240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67241⟩, True.intro⟩, step67242⟩, True.intro⟩, step67243⟩, step67244⟩, True.intro⟩, step67245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35376 : Forces 14 118 11 [1,8,7,0,0,10,3,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x6cd5a8daa520e29062278c41852082902),(333,p 0x6cd5a8aaa4a0e21061e58841842082102),(333,p 0x1b356a2a99083884187962106)] ?_
  decide +kernel

theorem step35377 : Forces 14 118 11 [1,8,7,0,0,0,3,10,0,5,0,4,2] [] Required := by
  refine priced 10001 [(233,p 0x6cd5a8b94940a49c8a278a41852082902),(232,p 0x6cd5a8a94940a49c8a258a41852082902),(930,p 0x6cd5a8a94940a49c8a258841842082102),(233,p 0x6cd5a8a94940a49c89e58841842082102)] ?_
  decide +kernel

theorem step35378 : Forces 14 118 11 [1,8,7,0,0,0,3,0,10,5,0,4,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step35379 : Forces 14 118 11 [1,8,7,0,0,0,3,0,0,5,10,4,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step18717 : Forces 14 118 10 [1,8,7,0,0,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step35373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35374⟩, step35375⟩, step35376⟩, True.intro⟩, step35377⟩, step35378⟩, True.intro⟩, step35379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9606 : Forces 14 118 9 [1,8,7,0,0,0,3,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18717
  decide +kernel

theorem step9607 : Forces 14 118 9 [1,0,7,8,0,0,3,0,0,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5ca41c9a2394818a3162882),(1,p 0x6cd5a8aaa4a0e44f18a4122082)] ?_
  decide +kernel

theorem step9608 : Forces 14 118 9 [1,0,7,0,8,0,3,0,0,5,0,4,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ab51b54a41c990628f1883162882),(185,p 0xd9ab51b54a41c990628d1483162882),(185,p 0xd9ab51554a41c890628b1483122082),(370,p 0xd9ab5154c941c88e628b10830e1882)] ?_
  decide +kernel

theorem step9609 : Forces 14 118 9 [1,0,7,0,0,8,3,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(588,p 0xd9ab51b54a41c520c44f1c83162882),(84,p 0xd9ab51b54a41c4a0c44d1483122082),(336,p 0xd9ab51554941c420c3cb1083122082),(295,p 0xd9ab5154c841c420c3c910830e1882),(42,p 0xd96b5154c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step9610 : Forces 14 118 9 [1,0,7,0,0,0,3,8,0,5,0,4,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab515292814939144b1483122082)] ?_
  decide +kernel

theorem step9611 : Forces 14 118 9 [1,0,7,0,0,0,3,0,8,5,0,4,2] [] Required := by
  refine priced 9997 [(204,p 0xd9ab50d5a4b94839544f1883162882),(544,p 0xd9ab50d5a4b94839344f1883162882),(204,p 0xd9ab50d5a4a94839344d1483122082),(68,p 0xd9ab50d5a4a9283913cb1083122082),(68,p 0x2d6b10840f14a50e1882),(205,p 0x18c60a1082)] ?_
  decide +kernel

theorem step9612 : Forces 14 118 9 [1,0,7,0,0,0,3,0,0,5,8,4,2] [] Required := by
  refine priced 58 [(4,p 0x36b94839344f1883162882),(2,p 0x2aa9283913cd1083122082),(2,p 0x9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step4057 : Forces 14 118 8 [1,0,7,0,0,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step9605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9606⟩, True.intro⟩, step9607⟩, step9608⟩, step9609⟩, True.intro⟩, step9610⟩, step9611⟩, True.intro⟩, step9612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4058 : Forces 14 118 8 [1,0,0,7,0,0,3,0,0,5,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36b9483934472906962882),(1,p 0x1b356a2aa9283913c62904922082)] ?_
  decide +kernel

theorem step4059 : Forces 14 118 8 [1,0,0,0,7,0,3,0,0,5,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a36a94839320c51e5962882),(417,p 0x1b356a2a992839120c51658e1882),(417,p 0x38a1082)] ?_
  decide +kernel

theorem step4060 : Forces 14 118 8 [1,0,0,0,0,7,3,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x1b356a36a94838941889e6922082),(666,p 0x1b356a2aa92838841879a4922082),(667,p 0x529438a1082)] ?_
  decide +kernel

theorem step4061 : Forces 14 118 8 [1,0,0,0,0,0,3,7,0,5,0,4,2] [] Required := by
  refine priced 10000 [(46,p 0x1b356a366a5035272aaa289a3082),(139,p 0x1b356a366a5035272a9a27962882),(602,p 0x1b356a2a525029272289a5922082),(602,p 0x1b356a2a52502527227964922082),(602,p 0xa1082)] ?_
  decide +kernel

theorem step4062 : Forces 14 118 8 [1,0,0,0,0,0,3,0,7,5,0,4,2] [] Required := by
  refine priced 10000 [(108,p 0x1b356a1ab49729072a99e6962882),(22,p 0x1b356a1ab49729072a89e6962882),(669,p 0x1b356a1ab49729072689e6962882),(108,p 0x1b356a1ab49729072689a5922082),(22,p 0x1b356a1ab4952907267964922082),(65,p 0x1b356a1ab4952507227924922082),(21,p 0x1b356a16b4952507227924922082)] ?_
  decide +kernel

theorem step4063 : Forces 14 118 8 [1,0,0,0,0,0,3,0,0,5,7,4,2] [] Required := by
  refine priced 58 [(4,p 0x6d729072689e6962882),(2,p 0x55525072279a4922082),(2,p 0x4d321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1840 : Forces 14 118 7 [1,0,0,0,0,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step4055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4056⟩, step4057⟩, step4058⟩, step4059⟩, step4060⟩, True.intro⟩, step4061⟩, step4062⟩, True.intro⟩, step4063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step957 : Forces 14 118 6 [1,0,0,0,0,0,3,0,0,5,0,4,2] [] Required := by
  refine advance 11 13 ?_ step1840
  decide +kernel

theorem step958 : Forces 14 118 6 [1,0,0,0,0,0,3,0,0,0,5,4,2] [] Required := by
  refine priced 10001 [(229,p 0x1b6d729072689e5962882),(138,p 0x1b6d325072689e5922082),(138,p 0x1b65325072279e5922082),(458,p 0x1b65325072279a5922082),(184,p 0x1b55325072279648e1882),(321,p 0x1955325071e79648e1882),(780,p 0x4d121071a59238a1082),(91,p 0x14a50a1082)] ?_
  decide +kernel

theorem step380 : Forces 14 118 5 [1,0,0,0,0,0,0,3,0,0,0,0,2] [4] Required := by
  refine priced 58 [(4,p 0x1b6db6cb4a0aa689e6962882),(2,p 0x1b6db54a4a09a279a4922082),(2,p 0x1b6d54c94a089e69238e1882),(3,p 0x358c0a1082)] ?_
  decide +kernel

theorem step1841 : Forces 14 118 7 [1,4,0,0,0,0,0,3,0,0,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb6db65a5055344f34518828c2),(2,p 0xdb6daa52504d13cd24418820c2),(2,p 0xdb6aa64a5044f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step1842 : Forces 14 118 7 [1,4,6,0,0,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 10002 [(469,p 0x6db6d72d282a9a268c41852082902),(78,p 0x6db6d72d28269a268c41852082902),(78,p 0x6db6d72d28268a268a41852082902),(703,p 0x6db5d529282289a58841842082102),(235,p 0x6db5d325282269a2108),(78,p 0x6d75532528226962108),(1172,p 0x6d75494a479a294a)] ?_
  decide +kernel

theorem step4064 : Forces 14 118 8 [1,4,0,6,0,0,0,3,0,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6db2d282a9a2394834518828c2),(2,p 0x6db6d529282689e314824418820c2),(2,p 0x1b6d54c94a089e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step4065 : Forces 14 118 8 [1,4,7,6,0,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 10001 [(71,p 0x36db6d9a941955320a40c51862883142),(71,p 0x36db6d9a94154d320a40c51862883142),(71,p 0x36db6d9a94154d320a40c51852882942),(23,p 0x36db6d9a94154d118a40a51852882942),(472,p 0x36db6b9694134d118a40a51852882942),(366,p 0x6db6d529282689e3148),(118,p 0x6db65529282689a2948),(154,p 0x1b6d54c94a089e314a),(1334,p 0x6318)] ?_
  decide +kernel

theorem step4066 : Forces 14 118 8 [1,4,0,6,7,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 10003 [(102,p 0x36db6d9694154c8314418834618830c2),(501,p 0x36db6d9694154c8314398834518828c2),(102,p 0x36db6b9694154c8314398834518828c2),(189,p 0x36db6b9694154c831439882c518828c2),(102,p 0x36db6b9494134c831439882c518828c2),(7,p 0x1b6d94c94a099e318a2c518828c2),(7,p 0x6db5d3252822318c2c518828c2)] ?_
  decide +kernel

end Pure14L118
