import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18699 : Forces 14 118 10 [1,7,0,0,0,0,3,0,5,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step35310 : Forces 14 118 11 [1,7,9,0,0,0,3,0,5,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step35311 : Forces 14 118 11 [1,7,9,10,0,0,3,0,5,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e4cf1ca40a51852882942),(1,p 0xdae52924c941c89e2948)] ?_
  decide +kernel

theorem step67150 : Forces 14 118 12 [1,7,9,0,10,0,3,0,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step67151 : Forces 14 118 12 [1,7,9,11,10,0,3,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step113727 : Forces 14 118 13 [1,7,9,0,10,11,3,0,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step113728 : Forces 14 118 13 [1,7,9,12,10,11,3,0,5,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step113729 : Forces 14 118 13 [1,7,9,0,10,11,3,12,5,0,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step113730 : Forces 14 118 13 [1,7,9,0,10,11,3,0,5,12,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step113731 : Forces 14 118 13 [1,7,9,0,10,11,3,0,5,0,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step67152 : Forces 14 118 12 [1,7,9,0,10,11,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step113727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113729⟩, True.intro⟩, step113730⟩, step113731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67153 : Forces 14 118 12 [1,7,9,0,10,0,3,11,5,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step67154 : Forces 14 118 12 [1,7,9,0,10,0,3,0,5,11,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step67155 : Forces 14 118 12 [1,7,9,0,10,0,3,0,5,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step35312 : Forces 14 118 11 [1,7,9,0,10,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step67150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67151⟩, True.intro⟩, step67152⟩, True.intro⟩, step67153⟩, True.intro⟩, step67154⟩, step67155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67156 : Forces 14 118 12 [1,7,9,0,0,10,3,0,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step67157 : Forces 14 118 12 [1,7,9,11,0,10,3,0,5,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa495290712830f1ca40a51852882942),(1,p 0x6d72949264a0e21061e2948)] ?_
  decide +kernel

theorem step113732 : Forces 14 118 13 [1,7,9,0,11,10,3,0,5,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step113733 : Forces 14 118 13 [1,7,9,12,11,10,3,0,5,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step113734 : Forces 14 118 13 [1,7,9,0,11,10,3,12,5,0,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step113735 : Forces 14 118 13 [1,7,9,0,11,10,3,0,5,12,0,4,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step113736 : Forces 14 118 13 [1,7,9,0,11,10,3,0,5,0,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step67158 : Forces 14 118 12 [1,7,9,0,11,10,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step113732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113734⟩, True.intro⟩, step113735⟩, step113736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67159 : Forces 14 118 12 [1,7,9,0,0,10,3,11,5,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step67160 : Forces 14 118 12 [1,7,9,0,0,10,3,0,5,11,0,4,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step67161 : Forces 14 118 12 [1,7,9,0,0,10,3,0,5,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step35313 : Forces 14 118 11 [1,7,9,0,0,10,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step67156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67157⟩, step67158⟩, True.intro⟩, True.intro⟩, step67159⟩, True.intro⟩, step67160⟩, step67161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35314 : Forces 14 118 11 [1,7,9,0,0,0,3,10,5,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x6d529491e5962106),(1,p 0x1754a5247962108)] ?_
  decide +kernel

theorem step35315 : Forces 14 118 11 [1,7,9,0,0,0,3,0,5,10,0,4,2] [] Required := by
  refine priced 10003 [(175,p 0x6cd5a86ad25ca41caa678c41852082902),(351,p 0x6cd5a86ad25ca41c9a278c41852082902),(176,p 0x6cd5a86ad254a41c9a278a41852082902),(351,p 0x6cd5a86ad254a41c99e68a41842082102),(175,p 0x1a294a)] ?_
  decide +kernel

theorem step35316 : Forces 14 118 11 [1,7,9,0,0,0,3,0,5,0,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step18700 : Forces 14 118 10 [1,7,9,0,0,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step35310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35311⟩, step35312⟩, step35313⟩, True.intro⟩, step35314⟩, True.intro⟩, step35315⟩, step35316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35317 : Forces 14 118 11 [1,7,0,9,0,0,3,0,5,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step35318 : Forces 14 118 11 [1,7,10,9,0,0,3,0,5,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e4cf1ca40a51852882942),(1,p 0xdae52924c941c89e2948)] ?_
  decide +kernel

theorem step35319 : Forces 14 118 11 [1,7,0,9,10,0,3,0,5,0,0,4,2] [] Required := by
  refine priced 9999 [(932,p 0x6db35492a520e4c831439882c518828c2),(85,p 0x6d72949264a0e44731439882c418820c2),(169,p 0x36a94a493250722398a24318818c2),(85,p 0x3652944c941c398c24318818c2)] ?_
  decide +kernel

theorem step67162 : Forces 14 118 12 [1,7,0,9,0,10,3,0,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step67163 : Forces 14 118 12 [1,7,11,9,0,10,3,0,5,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa495290712830f1ca40a51852882942),(1,p 0x6d72949264a0e21061e2948)] ?_
  decide +kernel

theorem step67164 : Forces 14 118 12 [1,7,0,9,11,10,3,0,5,0,0,4,2] [] Required := by
  refine priced 33 [(3,p 0x1b6cd524a948389418420a2c518828c2),(1,p 0xdae52924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step67165 : Forces 14 118 12 [1,7,0,9,0,10,3,11,5,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x1b6cb524529029472239482c418820c2),(2,p 0xdb65a9229481e394824418820c2),(1,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step67166 : Forces 14 118 12 [1,7,0,9,0,10,3,0,5,11,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435692a520e25061e39482c518828c2),(1,p 0x366ad42d692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step113737 : Forces 14 118 13 [1,7,0,9,0,10,3,0,5,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step113738 : Forces 14 118 13 [1,7,12,9,0,10,3,0,5,0,11,4,2] [] Required := by
  refine priced 10000 [(469,p 0x366a9254a41c4a0c3c72902946),(781,p 0x365a924c941c4a0c3c72902946),(312,p 0x152949264a0e21061e2948)] ?_
  decide +kernel

theorem step113739 : Forces 14 118 13 [1,7,0,9,12,10,3,0,5,0,11,4,2] [] Required := by
  refine priced 16 [(1,p 0x6cd524a9483894184a0a2c518828c2),(1,p 0x365a924c941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step113740 : Forces 14 118 13 [1,7,0,9,0,10,3,12,5,0,11,4,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step113741 : Forces 14 118 13 [1,7,0,9,0,10,3,0,5,12,11,4,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step67167 : Forces 14 118 12 [1,7,0,9,0,10,3,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step113737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113738⟩, True.intro⟩, step113739⟩, True.intro⟩, True.intro⟩, step113740⟩, True.intro⟩, step113741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35320 : Forces 14 118 11 [1,7,0,9,0,10,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step67162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67163⟩, True.intro⟩, step67164⟩, True.intro⟩, True.intro⟩, step67165⟩, True.intro⟩, step67166⟩, step67167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35321 : Forces 14 118 11 [1,7,0,9,0,0,3,10,5,0,0,4,2] [] Required := by
  refine priced 10002 [(193,p 0x6db35491aa40d51caa649483c618830c2),(77,p 0x6db35491aa40c51caa641483c518828c2),(464,p 0x6db354914a40a51c9a239482c518828c2),(231,p 0x1b54a524896294824318818c2),(155,p 0x6ca528796294824318818c2),(231,p 0x1b294a1e294a24318818c2)] ?_
  decide +kernel

theorem step35322 : Forces 14 118 11 [1,7,0,9,0,0,3,0,5,10,0,4,2] [] Required := by
  refine priced 10002 [(347,p 0x6cd5a86ad254a41caa239482c518828c2),(625,p 0x6cd5a86ad254a41c99e39482c518828c2),(139,p 0x6cd5a85ad254a41c99e314824418820c2),(70,p 0x365ad454941c89a294824418820c2)] ?_
  decide +kernel

theorem step67168 : Forces 14 118 12 [1,7,0,9,0,0,3,0,5,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step67169 : Forces 14 118 12 [1,7,11,9,0,0,3,0,5,0,10,4,2] [] Required := by
  refine priced 10002 [(870,p 0x1b35492a4a0e4cf1ca40a51852882942),(434,p 0x2e52924c941c89e2948),(435,p 0xa94a49325071e294a)] ?_
  decide +kernel

theorem step67170 : Forces 14 118 12 [1,7,0,9,11,0,3,0,5,0,10,4,2] [] Required := by
  refine priced 5001 [(484,p 0x1b35492a520e4c831439882c518828c2),(161,p 0x14a51325071e398a24318818c2)] ?_
  decide +kernel

theorem step67171 : Forces 14 118 12 [1,7,0,9,0,11,3,0,5,0,10,4,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step67172 : Forces 14 118 12 [1,7,0,9,0,0,3,11,5,0,10,4,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step67173 : Forces 14 118 12 [1,7,0,9,0,0,3,0,5,11,10,4,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step35323 : Forces 14 118 11 [1,7,0,9,0,0,3,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step67168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67169⟩, True.intro⟩, step67170⟩, step67171⟩, True.intro⟩, step67172⟩, True.intro⟩, step67173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18701 : Forces 14 118 10 [1,7,0,9,0,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step35317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35318⟩, True.intro⟩, step35319⟩, step35320⟩, True.intro⟩, step35321⟩, True.intro⟩, step35322⟩, step35323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18702 : Forces 14 118 10 [1,7,0,0,9,0,3,0,5,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a9254a41c990628f2c518828c2),(1,p 0xdae52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step35324 : Forces 14 118 11 [1,7,0,0,0,9,3,0,5,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step67174 : Forces 14 118 12 [1,7,10,0,0,9,3,0,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step67175 : Forces 14 118 12 [1,7,10,11,0,9,3,0,5,0,0,4,2] [] Required := by
  refine priced 9999 [(417,p 0x36d9aa49529071283111ca40c51852882942),(208,p 0xdb66a9254a41c4a0c3c72902946),(208,p 0xdb66a9254941c4a0c3c72902946),(625,p 0x6d72949264a0e21061e2948)] ?_
  decide +kernel

theorem step150750 : Forces 14 118 14 [1,7,10,0,11,9,3,0,5,0,0,4,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step150751 : Forces 14 118 14 [1,7,10,13,11,9,3,0,5,0,0,4,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step150752 : Forces 14 118 14 [1,7,10,0,11,9,3,13,5,0,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step150753 : Forces 14 118 14 [1,7,10,0,11,9,3,0,5,13,0,4,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step150754 : Forces 14 118 14 [1,7,10,0,11,9,3,0,5,0,13,4,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step113742 : Forces 14 118 13 [1,7,10,0,11,9,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step150750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150752⟩, True.intro⟩, step150753⟩, step150754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67176 : Forces 14 118 12 [1,7,10,0,11,9,3,0,5,0,0,4,2] [] Required := by
  refine advance 5 7 ?_ step113742
  decide +kernel

theorem step67177 : Forces 14 118 12 [1,7,10,0,0,9,3,11,5,0,0,4,2] [] Required := by
  refine priced 9998 [(370,p 0x36d9aa48c520528e29462678c41862083102),(371,p 0xdae529229481e68841842082102),(1481,p 0x1b54a5246922106)] ?_
  decide +kernel

theorem step67178 : Forces 14 118 12 [1,7,10,0,0,9,3,0,5,11,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad435692a520e29062278c41852082902),(527,p 0x366ad435692a520e25062278a41842082102),(526,p 0x5ad6)] ?_
  decide +kernel

theorem step67179 : Forces 14 118 12 [1,7,10,0,0,9,3,0,5,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step35325 : Forces 14 118 11 [1,7,10,0,0,9,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step67174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67175⟩, step67176⟩, True.intro⟩, True.intro⟩, step67177⟩, True.intro⟩, step67178⟩, step67179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67180 : Forces 14 118 12 [1,7,0,10,0,9,3,0,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step67181 : Forces 14 118 12 [1,7,11,10,0,9,3,0,5,0,0,4,2] [] Required := by
  refine priced 9999 [(417,p 0x36d9aa49529071283111ca40c51852882942),(208,p 0xdb66a9254a41c4a0c3c72902946),(208,p 0xdb66a9254941c4a0c3c72902946),(625,p 0x6d72949264a0e21061e2948)] ?_
  decide +kernel

theorem step67182 : Forces 14 118 12 [1,7,0,10,11,9,3,0,5,0,0,4,2] [] Required := by
  refine priced 33 [(3,p 0x1b6cd524a948389418420a2c518828c2),(1,p 0xdae52924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step67183 : Forces 14 118 12 [1,7,0,10,0,9,3,11,5,0,0,4,2] [] Required := by
  refine priced 9998 [(217,p 0x1b6cb524529029472239482c418820c2),(544,p 0x1b6cb5245290294722394824418820c2),(217,p 0xdb65292294822394824418820c2),(326,p 0xdb6529229481e314824418820c2),(326,p 0x1b2d4a1e294824418820c2)] ?_
  decide +kernel

theorem step67184 : Forces 14 118 12 [1,7,0,10,0,9,3,0,5,11,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x366ad435692a520e25061e39482c518828c2),(1,p 0x366ad42d692a520e25061e39482c418820c2)] ?_
  decide +kernel

theorem step150755 : Forces 14 118 14 [1,7,0,10,0,9,3,0,5,0,11,4,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step150756 : Forces 14 118 14 [1,7,13,10,0,9,3,0,5,0,11,4,2] [] Required := by
  refine priced 25 [(2,p 0x36629254941c4a0c3c72902946),(1,p 0x365a924c941c4a0c3c72902946),(1,p 0x172949264a0e21061e2948)] ?_
  decide +kernel

theorem step150757 : Forces 14 118 14 [1,7,0,10,13,9,3,0,5,0,11,4,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step150758 : Forces 14 118 14 [1,7,0,10,0,9,3,13,5,0,11,4,2] [] Required := by
  refine priced 10 [(1,p 0x365a9229481e394824418820c2),(1,p 0x1729491e294824318818c2)] ?_
  decide +kernel

theorem step150759 : Forces 14 118 14 [1,7,0,10,0,9,3,0,5,13,11,4,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step113743 : Forces 14 118 13 [1,7,0,10,0,9,3,0,5,0,11,4,2] [] Required := by
  refine splitGap ?_ step150755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150756⟩, True.intro⟩, step150757⟩, True.intro⟩, True.intro⟩, step150758⟩, True.intro⟩, step150759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67185 : Forces 14 118 12 [1,7,0,10,0,9,3,0,5,0,11,4,2] [] Required := by
  refine advance 5 7 ?_ step113743
  decide +kernel

theorem step35326 : Forces 14 118 11 [1,7,0,10,0,9,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step67180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67181⟩, True.intro⟩, step67182⟩, True.intro⟩, True.intro⟩, step67183⟩, True.intro⟩, step67184⟩, step67185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35327 : Forces 14 118 11 [1,7,0,0,10,9,3,0,5,0,0,4,2] [] Required := by
  refine priced 10002 [(804,p 0x6db35492a520e250612828f34518828c2),(89,p 0x6db35492a520e250610828f2c418820c2),(178,p 0x1b5ca52499083891c318818c2),(90,p 0x1b54a52499083891c318818c2),(178,p 0x1b54a52489083891c318818c2)] ?_
  decide +kernel

theorem step35328 : Forces 14 118 11 [1,7,0,0,0,9,3,10,5,0,0,4,2] [] Required := by
  refine priced 10000 [(215,p 0x6db35491aa40b51c5a8c5533c718838c2),(215,p 0x1b6cb524529044d24418820c2),(753,p 0x1b6ca52452903cd24418820c2),(322,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step35329 : Forces 14 118 11 [1,7,0,0,0,9,3,0,5,10,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0x6cd5a86ad254a41c520c4cf34518828c2),(741,p 0x6cd5a86ad254a41c4a0c3cf2c418820c2),(370,p 0x529418c6),(741,p 0x18c6)] ?_
  decide +kernel

theorem step67186 : Forces 14 118 12 [1,7,0,0,0,9,3,0,5,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step150760 : Forces 14 118 14 [1,7,11,0,0,9,3,0,5,0,10,4,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e25062278c41852082902),(2,p 0x1b29492a4a0e21061e68841842082102),(2,p 0x14a51321071a2108)] ?_
  decide +kernel

theorem step150761 : Forces 14 118 14 [1,7,11,13,0,9,3,0,5,0,10,4,2] [] Required := by
  refine priced 11 [(1,p 0x366a9254941c4a0c3c72902946),(2,p 0x529444841c294a),(2,p 0x294a)] ?_
  decide +kernel

theorem step150762 : Forces 14 118 14 [1,7,11,0,13,9,3,0,5,0,10,4,2] [] Required := by
  refine priced 10000 [(714,p 0x6cd524992838941878a41842082102),(1429,p 0xb94a4932507162106)] ?_
  decide +kernel

theorem step150763 : Forces 14 118 14 [1,7,11,0,0,9,3,13,5,0,10,4,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step150764 : Forces 14 118 14 [1,7,11,0,0,9,3,0,5,13,10,4,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step113744 : Forces 14 118 13 [1,7,11,0,0,9,3,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step150760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150761⟩, step150762⟩, True.intro⟩, True.intro⟩, step150763⟩, True.intro⟩, step150764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67187 : Forces 14 118 12 [1,7,11,0,0,9,3,0,5,0,10,4,2] [] Required := by
  refine advance 5 7 ?_ step113744
  decide +kernel

theorem step67188 : Forces 14 118 12 [1,7,0,11,0,9,3,0,5,0,10,4,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step67189 : Forces 14 118 12 [1,7,0,0,11,9,3,0,5,0,10,4,2] [] Required := by
  refine priced 9998 [(769,p 0x1b35492a520e250610828f2c418820c2),(769,p 0x5ca524992838b24318818c2),(1539,p 0x1218c6)] ?_
  decide +kernel

theorem step67190 : Forces 14 118 12 [1,7,0,0,0,9,3,11,5,0,10,4,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step67191 : Forces 14 118 12 [1,7,0,0,0,9,3,0,5,11,10,4,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step35330 : Forces 14 118 11 [1,7,0,0,0,9,3,0,5,0,10,4,2] [] Required := by
  refine splitGap ?_ step67186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67187⟩, step67188⟩, step67189⟩, True.intro⟩, True.intro⟩, step67190⟩, True.intro⟩, step67191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18703 : Forces 14 118 10 [1,7,0,0,0,9,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step35324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35325⟩, step35326⟩, step35327⟩, True.intro⟩, True.intro⟩, step35328⟩, True.intro⟩, step35329⟩, step35330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18704 : Forces 14 118 10 [1,7,0,0,0,0,3,9,5,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a3934cf2c518828c2),(1,p 0x36a94a4912cb24318818c2)] ?_
  decide +kernel

theorem step18705 : Forces 14 118 10 [1,7,0,0,0,0,3,0,5,9,0,4,2] [] Required := by
  refine priced 10000 [(889,p 0xd9ab50d5a4a94839344f2c518828c2),(111,p 0xd9ab50d5a4a9483933cb24418820c2),(111,p 0xd9ab50b5a4a9483933cb24418820c2),(222,p 0x5ad621081e294a1c318818c2)] ?_
  decide +kernel

theorem step35331 : Forces 14 118 11 [1,7,0,0,0,0,3,0,5,0,9,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step67192 : Forces 14 118 12 [1,7,10,0,0,0,3,0,5,0,9,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a278c41852082902),(2,p 0x36529254941c89e68841842082102),(2,p 0x52944c841c79a2108)] ?_
  decide +kernel

theorem step67193 : Forces 14 118 12 [1,7,10,11,0,0,3,0,5,0,9,4,2] [] Required := by
  refine priced 10002 [(870,p 0x1b35492a4a0e4cf1ca40a51852882942),(434,p 0x2e52924c941c89e2948),(435,p 0xa94a49325071e294a)] ?_
  decide +kernel

theorem step113745 : Forces 14 118 13 [1,7,10,0,11,0,3,0,5,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step113746 : Forces 14 118 13 [1,7,10,12,11,0,3,0,5,0,9,4,2] [] Required := by
  refine priced 9999 [(769,p 0x1b35492a4a0e4c73143988),(769,p 0xb94a49325071e398a),(385,p 0x2a52924c941c398c)] ?_
  decide +kernel

theorem step113747 : Forces 14 118 13 [1,7,10,0,11,12,3,0,5,0,9,4,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113748 : Forces 14 118 13 [1,7,10,0,11,0,3,12,5,0,9,4,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113749 : Forces 14 118 13 [1,7,10,0,11,0,3,0,5,12,9,4,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step67194 : Forces 14 118 12 [1,7,10,0,11,0,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step113745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113746⟩, True.intro⟩, step113747⟩, True.intro⟩, step113748⟩, True.intro⟩, step113749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67195 : Forces 14 118 12 [1,7,10,0,0,11,3,0,5,0,9,4,2] [] Required := by
  refine priced 9999 [(1176,p 0x1b3549264a0e25061e68a41842082102),(589,p 0x14a51321071a2108),(1176,p 0x2108162108)] ?_
  decide +kernel

theorem step67196 : Forces 14 118 12 [1,7,10,0,0,0,3,11,5,0,9,4,2] [] Required := by
  refine priced 9998 [(476,p 0x1b35491aa40d51caa688a41852082902),(1905,p 0xa5287962108),(2381,p 0x162108)] ?_
  decide +kernel

theorem step67197 : Forces 14 118 12 [1,7,10,0,0,0,3,0,5,11,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a278c41852082902),(2,p 0x54941c89e68841842082102),(2,p 0x4c841c79a2108)] ?_
  decide +kernel

theorem step35332 : Forces 14 118 11 [1,7,10,0,0,0,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step67192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67193⟩, step67194⟩, step67195⟩, True.intro⟩, step67196⟩, True.intro⟩, step67197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67198 : Forces 14 118 12 [1,7,0,10,0,0,3,0,5,0,9,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step67199 : Forces 14 118 12 [1,7,11,10,0,0,3,0,5,0,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492a4a0e4cf1ca40a51852882942),(1,p 0x14a51321071e294a)] ?_
  decide +kernel

theorem step67200 : Forces 14 118 12 [1,7,0,10,11,0,3,0,5,0,9,4,2] [] Required := by
  refine priced 10001 [(909,p 0x1b35492a520e4c831439882c518828c2),(455,p 0xa94a49325071e398a24318818c2)] ?_
  decide +kernel

theorem step67201 : Forces 14 118 12 [1,7,0,10,0,11,3,0,5,0,9,4,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e25061e39482c418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step67202 : Forces 14 118 12 [1,7,0,10,0,0,3,11,5,0,9,4,2] [] Required := by
  refine priced 9999 [(476,p 0x1b35491aa40d51caa641482c518828c2),(1905,p 0x294a1e294a1c318818c2),(2381,p 0x294a)] ?_
  decide +kernel

theorem step67203 : Forces 14 118 12 [1,7,0,10,0,0,3,0,5,11,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step35333 : Forces 14 118 11 [1,7,0,10,0,0,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step67198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67199⟩, True.intro⟩, step67200⟩, step67201⟩, True.intro⟩, step67202⟩, True.intro⟩, step67203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67204 : Forces 14 118 12 [1,7,0,0,10,0,3,0,5,0,9,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step113750 : Forces 14 118 13 [1,7,11,0,10,0,3,0,5,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step113751 : Forces 14 118 13 [1,7,11,12,10,0,3,0,5,0,9,4,2] [] Required := by
  refine priced 10001 [(909,p 0x1b35492a520e4c83143988),(455,p 0xa94a49325071e398a)] ?_
  decide +kernel

theorem step113752 : Forces 14 118 13 [1,7,11,0,10,12,3,0,5,0,9,4,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step113753 : Forces 14 118 13 [1,7,11,0,10,0,3,12,5,0,9,4,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step113754 : Forces 14 118 13 [1,7,11,0,10,0,3,0,5,12,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step67205 : Forces 14 118 12 [1,7,11,0,10,0,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step113750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113751⟩, True.intro⟩, step113752⟩, True.intro⟩, step113753⟩, True.intro⟩, step113754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67206 : Forces 14 118 12 [1,7,0,11,10,0,3,0,5,0,9,4,2] [] Required := by
  refine priced 10001 [(909,p 0x1b35492a520e4c831439882c518828c2),(455,p 0xa94a49325071e398a24318818c2)] ?_
  decide +kernel

theorem step67207 : Forces 14 118 12 [1,7,0,0,10,11,3,0,5,0,9,4,2] [] Required := by
  refine priced 10000 [(833,p 0x1b35492a4a0e250610828f2c418820c2),(834,p 0x5ca524992838b24318818c2),(833,p 0x1218c6)] ?_
  decide +kernel

theorem step67208 : Forces 14 118 12 [1,7,0,0,10,0,3,11,5,0,9,4,2] [] Required := by
  refine priced 10002 [(741,p 0x1b354916a40a51c992628f2c518828c2),(370,p 0x54a52478c628b1c318818c2),(370,p 0x1529490e630b1c318818c2),(371,p 0x294a0e630b1c318818c2)] ?_
  decide +kernel

theorem step67209 : Forces 14 118 12 [1,7,0,0,10,0,3,0,5,11,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step35334 : Forces 14 118 11 [1,7,0,0,10,0,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step67204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67205⟩, step67206⟩, True.intro⟩, step67207⟩, True.intro⟩, step67208⟩, True.intro⟩, step67209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35335 : Forces 14 118 11 [1,7,0,0,0,10,3,0,5,0,9,4,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step35336 : Forces 14 118 11 [1,7,0,0,0,0,3,10,5,0,9,4,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step35337 : Forces 14 118 11 [1,7,0,0,0,0,3,0,5,10,9,4,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step18706 : Forces 14 118 10 [1,7,0,0,0,0,3,0,5,0,9,4,2] [] Required := by
  refine splitGap ?_ step35331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35332⟩, step35333⟩, step35334⟩, step35335⟩, True.intro⟩, step35336⟩, True.intro⟩, step35337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9587 : Forces 14 118 9 [1,7,0,0,0,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step18699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18700⟩, step18701⟩, step18702⟩, step18703⟩, True.intro⟩, step18704⟩, True.intro⟩, step18705⟩, step18706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4047 : Forces 14 118 8 [1,7,0,0,0,0,3,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step9587
  decide +kernel

theorem step9588 : Forces 14 118 9 [1,0,7,0,0,0,3,0,5,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f1883162882),(2,p 0x1b6ca524a9283913cd1083122082),(2,p 0x1b294a26420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step35338 : Forces 14 118 11 [1,8,7,0,0,0,3,0,5,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step35339 : Forces 14 118 11 [1,8,7,10,0,0,3,0,5,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e4cf1ca40a51852882942),(1,p 0xdae52924c941c89e2948)] ?_
  decide +kernel

theorem step35340 : Forces 14 118 11 [1,8,7,0,10,0,3,0,5,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e4c831478a41852082902),(1,p 0x1b5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step67210 : Forces 14 118 12 [1,8,7,0,0,10,3,0,5,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step67211 : Forces 14 118 12 [1,8,7,11,0,10,3,0,5,0,0,4,2] [] Required := by
  refine priced 9999 [(417,p 0x36d9aa49529071283111ca40c51852882942),(208,p 0xdb66a9254a41c4a0c3c72902946),(208,p 0xdb66a9254941c4a0c3c72902946),(625,p 0x6d72949264a0e21061e2948)] ?_
  decide +kernel

theorem step67212 : Forces 14 118 12 [1,8,7,0,11,10,3,0,5,0,0,4,2] [] Required := by
  refine priced 9998 [(645,p 0x36d9aa495290712830841478c41852082902),(161,p 0x1b6cd524a94838941878a41842082102),(323,p 0x36b94a4932507122106),(161,p 0x36a94a4932507122106),(323,p 0x36a94a4932107122106)] ?_
  decide +kernel

theorem step67213 : Forces 14 118 12 [1,8,7,0,0,10,3,11,5,0,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step67214 : Forces 14 118 12 [1,8,7,0,0,10,3,0,5,11,0,4,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step67215 : Forces 14 118 12 [1,8,7,0,0,10,3,0,5,0,11,4,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step35341 : Forces 14 118 11 [1,8,7,0,0,10,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step67210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step67211⟩, step67212⟩, True.intro⟩, True.intro⟩, step67213⟩, True.intro⟩, step67214⟩, step67215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35342 : Forces 14 118 11 [1,8,7,0,0,0,3,10,5,0,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step35343 : Forces 14 118 11 [1,8,7,0,0,0,3,0,5,10,0,4,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step35344 : Forces 14 118 11 [1,8,7,0,0,0,3,0,5,0,10,4,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step18707 : Forces 14 118 10 [1,8,7,0,0,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step35338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35339⟩, step35340⟩, step35341⟩, True.intro⟩, step35342⟩, True.intro⟩, step35343⟩, step35344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9589 : Forces 14 118 9 [1,8,7,0,0,0,3,0,5,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step18707
  decide +kernel

theorem step9590 : Forces 14 118 9 [1,0,7,8,0,0,3,0,5,0,0,4,2] [] Required := by
  refine priced 10002 [(126,p 0xdb66a925ca41c9a239481ca3162882),(462,p 0xdb66a925ca41c9a2394818a3162882),(126,p 0xdb66a9254a41c9a2394818a3162882),(84,p 0xdb66a924c941c99e314814a3122082),(294,p 0x6d72949264a0e44f14a4122082),(42,p 0x1b5ca524990838f14a5122082),(295,p 0x1b54a524990838f14a5122082)] ?_
  decide +kernel

theorem step9591 : Forces 14 118 9 [1,0,7,0,8,0,3,0,5,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a9254a41c990628f1483162882),(1,p 0xdae52924c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step9592 : Forces 14 118 9 [1,0,7,0,0,8,3,0,5,0,0,4,2] [] Required := by
  refine priced 10005 [(299,p 0xdb66a9254a41c4a0c44f1c83162882),(298,p 0xdb66a9254a41c4a0c44f1483122082),(299,p 0xdb66a9254941c4a0c3cf1483122082),(149,p 0xdae52924c941c420c3cb1083122082),(448,p 0x6d52949264a0e3c910830e1882)] ?_
  decide +kernel

theorem step9593 : Forces 14 118 9 [1,0,7,0,0,0,3,8,5,0,0,4,2] [] Required := by
  refine priced 10003 [(345,p 0xdb66a922d4814a3954cf1c83162882),(345,p 0xdb66a922d4814a39344f1883162882),(1034,p 0x36a94a48f2c910830e1882),(173,p 0x14a50a1082)] ?_
  decide +kernel

theorem step9594 : Forces 14 118 9 [1,0,7,0,0,0,3,0,5,8,0,4,2] [] Required := by
  refine priced 9997 [(204,p 0xd9ab50d5a4b94839544f1883162882),(544,p 0xd9ab50d5a4b94839344f1883162882),(204,p 0xd9ab50d5a4a94839344d1483122082),(68,p 0xd9ab50d5a4a9283913cb1083122082),(68,p 0x2d6b10840f14a50e1882),(205,p 0x18c60a1082)] ?_
  decide +kernel

theorem step9595 : Forces 14 118 9 [1,0,7,0,0,0,3,0,5,0,8,4,2] [] Required := by
  refine priced 10000 [(248,p 0x6cd524b9483934cf1c83162882),(32,p 0x6cd524a9283913cb1483122082),(745,p 0x6cb52499283913cb1483122082),(683,p 0x5ca524992838f3cb10830e1882),(155,p 0x5ca524992838f2c910830e1882)] ?_
  decide +kernel

theorem step4048 : Forces 14 118 8 [1,0,7,0,0,0,3,0,5,0,0,4,2] [] Required := by
  refine splitGap ?_ step9588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9589⟩, True.intro⟩, step9590⟩, step9591⟩, step9592⟩, True.intro⟩, step9593⟩, True.intro⟩, step9594⟩, step9595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4049 : Forces 14 118 8 [1,0,0,7,0,0,3,0,5,0,0,4,2] [] Required := by
  refine priced 10001 [(556,p 0x1b6cd524a9483934472905962882),(138,p 0x1b6cd524a9483933c72905922082),(278,p 0x1b6cb524a9283933c72905922082),(139,p 0x1b6cb52499283933c72905922082),(278,p 0x6ca528992838f2c529048e1882)] ?_
  decide +kernel

theorem step4050 : Forces 14 118 8 [1,0,0,0,7,0,3,0,5,0,0,4,2] [] Required := by
  refine priced 9997 [(476,p 0x1b6cd524b94839324c51e6962882),(476,p 0x1b6cd524a94839324c51e5962882),(953,p 0xb5ac38a1082)] ?_
  decide +kernel

theorem step4051 : Forces 14 118 8 [1,0,0,0,0,7,3,0,5,0,0,4,2] [] Required := by
  refine priced 10000 [(111,p 0x1b6cd524a94838941899e7962882),(445,p 0x1b6cd524a94838941889e5922082),(222,p 0x1b6cd524a92838941889e5922082),(333,p 0x1b6cb524992838941879e5922082),(222,p 0x1b54a524992838841879648e1882),(889,p 0x38a1082)] ?_
  decide +kernel

theorem step4052 : Forces 14 118 8 [1,0,0,0,0,0,3,7,5,0,0,4,2] [] Required := by
  refine priced 10000 [(271,p 0x1b6cd5246a9035472a9a67962882),(407,p 0x1b6cd5245a902947269a25962882),(34,p 0x1b5ca52452902947265964922082),(169,p 0x6d529492259648e1882),(238,p 0x1b294a1e59648e1882),(169,p 0x1b294a1e59248e1882)] ?_
  decide +kernel

theorem step4053 : Forces 14 118 8 [1,0,0,0,0,0,3,0,5,7,0,4,2] [] Required := by
  refine priced 10000 [(108,p 0x1b356a1ab49729072a99e6962882),(22,p 0x1b356a1ab49729072a89e6962882),(669,p 0x1b356a1ab49729072689e6962882),(108,p 0x1b356a1ab49729072689a5922082),(22,p 0x1b356a1ab4952907267964922082),(65,p 0x1b356a1ab4952507227924922082),(21,p 0x1b356a16b4952507227924922082)] ?_
  decide +kernel

end Pure14L118
