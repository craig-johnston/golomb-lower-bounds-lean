import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7666 : Forces 15 137 11 [1,6,0,0,0,0,9,0,4,0,0,8,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524b94839344f34518828c2),(2,p 0x1d5cb524a9283913cd24418820c2),(2,p 0x1754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step7667 : Forces 15 137 11 [1,6,10,0,0,0,9,0,4,0,0,8,3,2] [] Required := by
  refine priced 10000 [(750,p 0xeb25a9254941c89e58a41842082102),(500,p 0xeae5a924c941c79e58841842082102),(83,p 0xbaa52924c941c79a58841842082102),(667,p 0x2ea94a49321071e6922106),(83,p 0x2ea94a49321071e5922106),(167,p 0xbaa529221081e5922106),(750,p 0x2ea94a4884207962108)] ?_
  decide +kernel

theorem step28442 : Forces 15 137 13 [1,6,0,10,0,0,9,0,4,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28443 : Forces 15 137 13 [1,6,12,10,0,0,9,0,4,0,0,8,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d5cb524a92838f3452902946),(1428,p 0x2ea94a48942079a2948)] ?_
  decide +kernel

theorem step38385 : Forces 15 137 15 [1,6,0,10,12,0,9,0,4,0,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step38386 : Forces 15 137 15 [1,6,14,10,12,0,9,0,4,0,0,8,3,2] [] Required := by
  refine priced 6 [(1,p 0x7572d492a4a0e4473143188)] ?_
  decide +kernel

theorem step40322 : Forces 15 137 16 [1,6,0,10,12,14,9,0,4,0,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step40323 : Forces 15 137 16 [1,6,15,10,12,14,9,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step42030 : Forces 15 137 17 [1,6,0,10,12,14,9,15,4,0,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step42031 : Forces 15 137 17 [1,6,16,10,12,14,9,15,4,0,0,8,3,2] [] Required := by
  refine collision 2 5 5 8 38 ?_
  decide +kernel

theorem step42032 : Forces 15 137 17 [1,6,0,10,12,14,9,15,4,16,0,8,3,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step42033 : Forces 15 137 17 [1,6,0,10,12,14,9,15,4,0,16,8,3,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step40324 : Forces 15 137 16 [1,6,0,10,12,14,9,15,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step42030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42032⟩, step42033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40325 : Forces 15 137 16 [1,6,0,10,12,14,9,0,4,15,0,8,3,2] [] Required := by
  refine priced 9997 [(833,p 0xe9cb50e5a4a948389418420a34518828c2),(1667,p 0x842018c6)] ?_
  decide +kernel

theorem step40326 : Forces 15 137 16 [1,6,0,10,12,14,9,0,4,0,15,8,3,2] [] Required := by
  refine collision 4 6 10 13 26 ?_
  decide +kernel

theorem step38387 : Forces 15 137 15 [1,6,0,10,12,14,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step40322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40324⟩, True.intro⟩, step40325⟩, step40326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38388 : Forces 15 137 15 [1,6,0,10,12,0,9,14,4,0,0,8,3,2] [] Required := by
  refine priced 9999 [(625,p 0x3ae9ca48b520528e4c9314398834518828c2),(937,p 0x65529491e318a24318818c2)] ?_
  decide +kernel

theorem step38389 : Forces 15 137 15 [1,6,0,10,12,0,9,0,4,14,0,8,3,2] [] Required := by
  refine priced 9997 [(833,p 0x3a72d439692a520e4c8314398834518828c2),(1250,p 0x12840631818c6),(417,p 0x631818c6)] ?_
  decide +kernel

theorem step38390 : Forces 15 137 15 [1,6,0,10,12,0,9,0,4,0,14,8,3,2] [] Required := by
  refine collision 3 5 10 12 22 ?_
  decide +kernel

theorem step35130 : Forces 15 137 14 [1,6,0,10,12,0,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step38385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38386⟩, True.intro⟩, True.intro⟩, step38387⟩, True.intro⟩, step38388⟩, True.intro⟩, step38389⟩, step38390⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28444 : Forces 15 137 13 [1,6,0,10,12,0,9,0,4,0,0,8,3,2] [] Required := by
  refine advance 11 14 ?_ step35130
  decide +kernel

theorem step38391 : Forces 15 137 15 [1,6,0,10,0,12,9,0,4,0,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step38392 : Forces 15 137 15 [1,6,14,10,0,12,9,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step40327 : Forces 15 137 16 [1,6,0,10,14,12,9,0,4,0,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step40328 : Forces 15 137 16 [1,6,15,10,14,12,9,0,4,0,0,8,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step40329 : Forces 15 137 16 [1,6,0,10,14,12,9,15,4,0,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step42034 : Forces 15 137 17 [1,6,0,10,14,12,9,0,4,15,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4b948389418420a34518828c2),(2,p 0x74b5a85ad254941c420c24418820c2),(2,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step42035 : Forces 15 137 17 [1,6,16,10,14,12,9,0,4,15,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 26 ?_
  decide +kernel

theorem step42036 : Forces 15 137 17 [1,6,0,10,14,12,9,16,4,15,0,8,3,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step42037 : Forces 15 137 17 [1,6,0,10,14,12,9,0,4,15,16,8,3,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step40330 : Forces 15 137 16 [1,6,0,10,14,12,9,0,4,15,0,8,3,2] [] Required := by
  refine splitGap ?_ step42034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42036⟩, True.intro⟩, True.intro⟩, step42037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40331 : Forces 15 137 16 [1,6,0,10,14,12,9,0,4,0,15,8,3,2] [] Required := by
  refine collision 4 6 10 13 26 ?_
  decide +kernel

theorem step38393 : Forces 15 137 15 [1,6,0,10,14,12,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step40327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40329⟩, True.intro⟩, step40330⟩, step40331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38394 : Forces 15 137 15 [1,6,0,10,0,12,9,14,4,0,0,8,3,2] [] Required := by
  refine priced 6 [(1,p 0xeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step38395 : Forces 15 137 15 [1,6,0,10,0,12,9,0,4,14,0,8,3,2] [] Required := by
  refine priced 50 [(2,p 0x3a72d439692e520e290622394834518828c2),(1,p 0x3a72d439692a520e25061e394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(8,p 0x10840529418c6)] ?_
  decide +kernel

theorem step38396 : Forces 15 137 15 [1,6,0,10,0,12,9,0,4,0,14,8,3,2] [] Required := by
  refine priced 10003 [(124,p 0x1d39492e520e25061e394834518828c2),(62,p 0x1d39492e520e25061e39482c418820c2),(125,p 0x1d39492a4a0e25061e39482c418820c2),(1242,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step35131 : Forces 15 137 14 [1,6,0,10,0,12,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step38391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38392⟩, True.intro⟩, step38393⟩, True.intro⟩, True.intro⟩, step38394⟩, True.intro⟩, step38395⟩, step38396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28445 : Forces 15 137 13 [1,6,0,10,0,12,9,0,4,0,0,8,3,2] [] Required := by
  refine advance 11 14 ?_ step35131
  decide +kernel

theorem step28446 : Forces 15 137 13 [1,6,0,10,0,0,9,12,4,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x2e529434529418c6)] ?_
  decide +kernel

theorem step28447 : Forces 15 137 13 [1,6,0,10,0,0,9,0,4,12,0,8,3,2] [] Required := by
  refine priced 9999 [(417,p 0x74e5a872d25ca41c99e394834518828c2),(416,p 0x74e5a86ad254a41c99e39482c418820c2),(2917,p 0x421034529418c6)] ?_
  decide +kernel

theorem step28448 : Forces 15 137 13 [1,6,0,10,0,0,9,0,4,0,12,8,3,2] [] Required := by
  refine priced 1000000 [(11905,p 0x3a72925ca41caa6394834618830c2),(23809,p 0x3a72925ca41caa6394834518828c2),(11905,p 0x3a72925ca41c9a6394834518828c2),(47619,p 0x2e5a9254941c89e31482c418820c2),(11905,p 0x2e5a9254941c89e29482c418820c2),(11905,p 0x2a52924c941c79a294824318818c2),(11904,p 0xa94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step16776 : Forces 15 137 12 [1,6,0,10,0,0,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step28442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28443⟩, True.intro⟩, step28444⟩, step28445⟩, True.intro⟩, step28446⟩, True.intro⟩, step28447⟩, step28448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7668 : Forces 15 137 11 [1,6,0,10,0,0,9,0,4,0,0,8,3,2] [] Required := by
  refine advance 11 13 ?_ step16776
  decide +kernel

theorem step7669 : Forces 15 137 11 [1,6,0,0,10,0,9,0,4,0,0,8,3,2] [] Required := by
  refine priced 10000 [(714,p 0xeba729254a41c992628f34518828c2),(715,p 0xcaa52924c941c78c628b24318818c2)] ?_
  decide +kernel

theorem step28449 : Forces 15 137 13 [1,6,0,0,0,10,9,0,4,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step28450 : Forces 15 137 13 [1,6,12,0,0,10,9,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step38397 : Forces 15 137 15 [1,6,0,12,0,10,9,0,4,0,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step38398 : Forces 15 137 15 [1,6,14,12,0,10,9,0,4,0,0,8,3,2] [] Required := by
  refine priced 10002 [(476,p 0x7572d492a4a0e21061e3148),(953,p 0x3ab94a49325071e3148),(476,p 0xbaa52924c841c314a),(1905,p 0x2ea94a488420294a)] ?_
  decide +kernel

theorem step40332 : Forces 15 137 16 [1,6,0,12,14,10,9,0,4,0,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step40333 : Forces 15 137 16 [1,6,15,12,14,10,9,0,4,0,0,8,3,2] [] Required := by
  refine collision 1 4 4 7 33 ?_
  decide +kernel

theorem step40334 : Forces 15 137 16 [1,6,0,12,14,10,9,15,4,0,0,8,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step40335 : Forces 15 137 16 [1,6,0,12,14,10,9,0,4,15,0,8,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step40336 : Forces 15 137 16 [1,6,0,12,14,10,9,0,4,0,15,8,3,2] [] Required := by
  refine collision 3 5 10 13 26 ?_
  decide +kernel

theorem step38399 : Forces 15 137 15 [1,6,0,12,14,10,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step40332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40334⟩, True.intro⟩, step40335⟩, step40336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38400 : Forces 15 137 15 [1,6,0,12,0,10,9,14,4,0,0,8,3,2] [] Required := by
  refine priced 10003 [(323,p 0x3ae9ca48b520528e294626414834618830c2),(967,p 0xeae5a9229481e314824418820c2),(323,p 0xa94a48529418c6)] ?_
  decide +kernel

theorem step38401 : Forces 15 137 15 [1,6,0,12,0,10,9,0,4,14,0,8,3,2] [] Required := by
  refine priced 9999 [(448,p 0x3a72d439692e520e290626394834518828c2),(298,p 0x3a72d439692a520e250622394834518828c2),(597,p 0x16b589420294a1c318818c2),(747,p 0x10840529418c6)] ?_
  decide +kernel

theorem step38402 : Forces 15 137 15 [1,6,0,12,0,10,9,0,4,0,14,8,3,2] [] Required := by
  refine priced 10003 [(124,p 0x1d39492e520e25061e394834518828c2),(62,p 0x1d39492e520e25061e39482c418820c2),(125,p 0x1d39492a4a0e25061e39482c418820c2),(1242,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step35132 : Forces 15 137 14 [1,6,0,12,0,10,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step38397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38398⟩, True.intro⟩, step38399⟩, True.intro⟩, True.intro⟩, step38400⟩, True.intro⟩, step38401⟩, step38402⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28451 : Forces 15 137 13 [1,6,0,12,0,10,9,0,4,0,0,8,3,2] [] Required := by
  refine advance 11 14 ?_ step35132
  decide +kernel

theorem step28452 : Forces 15 137 13 [1,6,0,0,12,10,9,0,4,0,0,8,3,2] [] Required := by
  refine priced 9997 [(526,p 0x75d39492e520e250610828f34518828c2),(1579,p 0x1954a524990838b1c318818c2),(1053,p 0x2108)] ?_
  decide +kernel

theorem step28453 : Forces 15 137 13 [1,6,0,0,0,10,9,12,4,0,0,8,3,2] [] Required := by
  refine priced 1000001 [(11905,p 0x75d394916a40a51c528c4cf34618830c2),(23809,p 0x75d394916a40a51c528c4cf34518828c2),(11905,p 0x3ae9ca48b520528e4cf34518828c2),(47619,p 0x1d5cb52452903cd2c418820c2),(11905,p 0x1d5cb52452903cb2c418820c2),(11905,p 0xbaa529234b24318818c2),(11904,p 0xbaa52923491c318818c2)] ?_
  decide +kernel

theorem step28454 : Forces 15 137 13 [1,6,0,0,0,10,9,0,4,12,0,8,3,2] [] Required := by
  refine priced 10003 [(488,p 0x74e5a872d25ca41c520c4cf2c518828c2),(244,p 0x74e5a872d254a41c4a0c3cd2c418820c2),(731,p 0x2d6b26420e3491c318818c2),(1708,p 0x59218c6)] ?_
  decide +kernel

theorem step28455 : Forces 15 137 13 [1,6,0,0,0,10,9,0,4,0,12,8,3,2] [] Required := by
  refine priced 1000001 [(11905,p 0x3a72925ca41c520c4cf34618830c2),(23809,p 0x3a72925ca41c520c4cf34518828c2),(11905,p 0x3a72925ca41c4a0c4cf34518828c2),(47619,p 0x2e5a9254941c420c3cd2c418820c2),(11905,p 0x2e5a9254941c420c3cb2c418820c2),(11905,p 0x152949264a0e34b24318818c2),(11904,p 0x15294926420e3491c318818c2)] ?_
  decide +kernel

theorem step16777 : Forces 15 137 12 [1,6,0,0,0,10,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step28449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28450⟩, step28451⟩, step28452⟩, True.intro⟩, True.intro⟩, step28453⟩, True.intro⟩, step28454⟩, step28455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7670 : Forces 15 137 11 [1,6,0,0,0,10,9,0,4,0,0,8,3,2] [] Required := by
  refine advance 11 13 ?_ step16777
  decide +kernel

theorem step7671 : Forces 15 137 11 [1,6,0,0,0,0,9,10,4,0,0,8,3,2] [] Required := by
  refine priced 10003 [(282,p 0xeba72922d4814a3934cf2c518828c2),(422,p 0x7572d4914a4113cd24418820c2),(1127,p 0x6d5294914a40f34b24318818c2),(423,p 0x5d529491e69618c6)] ?_
  decide +kernel

theorem step7672 : Forces 15 137 11 [1,6,0,0,0,0,9,0,4,10,0,8,3,2] [] Required := by
  refine priced 9999 [(769,p 0xe9cb50e5a4a9483933cf34518828c2),(769,p 0xb5ac990838f3491c318818c2),(770,p 0x94206962108)] ?_
  decide +kernel

theorem step7673 : Forces 15 137 11 [1,6,0,0,0,0,9,0,4,0,10,8,3,2] [] Required := by
  refine priced 10000 [(157,p 0x74e524b9483934cf2c518828c2),(217,p 0x74d524a94839344f2c418820c2),(571,p 0x64b52499283913cd2c418820c2),(59,p 0x64b524992838f3cd2c418820c2),(236,p 0x5ca524992838f3cb24318818c2),(335,p 0x5ca524992838f3cb1c318818c2),(236,p 0x5ca524992838f2cb1c318818c2)] ?_
  decide +kernel

theorem step3119 : Forces 15 137 10 [1,6,0,0,0,0,9,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step7666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7667⟩, step7668⟩, step7669⟩, step7670⟩, True.intro⟩, step7671⟩, True.intro⟩, step7672⟩, step7673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3120 : Forces 15 137 10 [1,6,0,0,0,0,0,9,4,0,0,8,3,2] [] Required := by
  refine collision 7 9 11 14 13 ?_
  decide +kernel

theorem step3121 : Forces 15 137 10 [1,6,0,0,0,0,0,0,4,9,0,8,3,2] [] Required := by
  refine collision 8 10 11 14 13 ?_
  decide +kernel

theorem step3122 : Forces 15 137 10 [1,6,0,0,0,0,0,0,4,0,9,8,3,2] [] Required := by
  refine priced 58 [(4,p 0xe98a49755344f34518828c2),(2,p 0xb96a4954d13cd24418820c2),(2,p 0xa94a49344f3491c318818c2)] ?_
  decide +kernel

theorem step585 : Forces 15 137 7 [1,0,6,0,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0xebae9ca4975d54cf1c831a3082),(741,p 0xebab96a4954d13cb1483122082),(370,p 0x3abaa52924cf34d10840e1882)] ?_
  decide +kernel

theorem step586 : Forces 15 137 7 [1,0,0,6,0,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 1000002 [(408,p 0xebae9ca49d5d554929079a3082),(19176,p 0xebae9ca4975554c729069a3082),(24072,p 0xebae9ca4975534472906962882),(7344,p 0xebab96a4955533c72905962882),(31415,p 0xebab96a4955533c62905922082),(33048,p 0xebab96a4954d13c62905922082),(6528,p 0x398c2a52924cf34529438a1082),(24480,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1125 : Forces 15 137 8 [1,0,0,0,6,0,0,0,4,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0xebae98a49755320c51e6962882),(2,p 0xebab96a4954d11cc51a4922082),(2,p 0xeaea94a49344f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step3123 : Forces 15 137 10 [1,7,0,0,6,0,0,0,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524baa990628f34518828c2),(2,p 0x75d5cb524aa688e628d24418820c2),(2,p 0x75754a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step7674 : Forces 15 137 11 [1,7,9,0,6,0,0,0,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d54c831478c41852082902),(2,p 0x3aeae5a9255344731468841842082102),(2,p 0x3abaa52924d13c63142108)] ?_
  decide +kernel

theorem step7675 : Forces 15 137 11 [1,7,9,10,6,0,0,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step7676 : Forces 15 137 11 [1,7,9,0,6,10,0,0,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step16778 : Forces 15 137 12 [1,7,9,0,6,0,10,0,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step16779 : Forces 15 137 12 [1,7,9,11,6,0,10,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step16780 : Forces 15 137 12 [1,7,9,0,6,11,10,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step16781 : Forces 15 137 12 [1,7,9,0,6,0,10,11,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(165,p 0xebae9ca48b5205a8e4c931478c41852082902),(579,p 0xebac96a48b520528e4c831468a41852082902),(413,p 0x75d5cb524529044731458a41842082102),(496,p 0x3abaa52923c63142108)] ?_
  decide +kernel

theorem step16782 : Forces 15 137 12 [1,7,9,0,6,0,10,0,4,11,0,0,3,2] [] Required := by
  refine priced 10003 [(364,p 0xeba72d439692e5a0e54931478e41862083102),(282,p 0xeba72d439692e520e4c931478c41852082902),(122,p 0xeba5ad42d692a520e44731468a41852082902),(101,p 0x74b5aca92838f18c5162106),(404,p 0x1d2d6b1284063182108)] ?_
  decide +kernel

theorem step16783 : Forces 15 137 12 [1,7,9,0,6,0,10,0,4,0,11,0,3,2] [] Required := by
  refine priced 10002 [(56,p 0xe9cc59d39492e520e4c931478c41862083102),(55,p 0xe9cc59d39492e520e4c931478c41852082902),(667,p 0xe9cc59d31492e520e4c931478c41852082902),(111,p 0xe9cc5972d492a4a0e3c731458a41842082102),(222,p 0x3a73165ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step16784 : Forces 15 137 12 [1,7,9,0,6,0,10,0,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7677 : Forces 15 137 11 [1,7,9,0,6,0,10,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16779⟩, True.intro⟩, step16780⟩, True.intro⟩, step16781⟩, True.intro⟩, step16782⟩, step16783⟩, step16784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7678 : Forces 15 137 11 [1,7,9,0,6,0,0,10,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(167,p 0x1d75d394916a4154c931478c41862083102),(500,p 0x1d75d314916a4154c931478c41852082902),(333,p 0x1d7572d4914a41344731458a41842082102),(333,p 0xeaea94a4913463142108)] ?_
  decide +kernel

theorem step7679 : Forces 15 137 11 [1,7,9,0,6,0,0,0,4,10,0,0,3,2] [] Required := by
  refine priced 10002 [(105,p 0x1d74e5a872d25d754931478c41862083102),(404,p 0x1d74e5a872d25d554931478c41862083102),(105,p 0x1d74e5a872d25d554931478c41852082902),(53,p 0x1d74e5a872d25d54c831478c41852082902),(140,p 0x1d74b5a85ad25553c731468a41852082902),(386,p 0xe96b5934463182108)] ?_
  decide +kernel

theorem step7680 : Forces 15 137 11 [1,7,9,0,6,0,0,0,4,0,10,0,3,2] [] Required := by
  refine priced 9998 [(654,p 0x1d398b3a72925d54c931478c41862083102),(32,p 0x1d398b3a72925d54c931468c41852082902),(98,p 0x1d398b2e5a925533c731458a41842082102),(196,p 0x74e62cb94a4934cf1cc5162106),(1013,p 0x2239ce)] ?_
  decide +kernel

theorem step7681 : Forces 15 137 11 [1,7,9,0,6,0,0,0,4,0,0,10,3,2] [] Required := by
  refine priced 10004 [(667,p 0xeba72925d54c931478c41862083102),(1333,p 0xb94a5133c63182108)] ?_
  decide +kernel

theorem step3124 : Forces 15 137 10 [1,7,9,0,6,0,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7675⟩, True.intro⟩, step7676⟩, step7677⟩, step7678⟩, True.intro⟩, step7679⟩, step7680⟩, step7681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3125 : Forces 15 137 10 [1,7,0,9,6,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10003 [(44,p 0x3aeba729265554931449883c618830c2),(44,p 0x3aeba7292655549314498834618830c2),(44,p 0x3aeba72925d5549314498834618830c2),(309,p 0x3aeba72925d54c9314398834518828c2),(264,p 0x3aeb25a925554c731439882c518828c2),(110,p 0x3aeae5a9255344731431882c518828c2),(242,p 0x3aeae5a9255344731431882c418820c2),(221,p 0xeaea94a4933c631818c6)] ?_
  decide +kernel

theorem step3126 : Forces 15 137 10 [1,7,0,0,6,9,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x3aeba72925d524e612728f34618830c2),(151,p 0x3aeba72925d524e612728f34518828c2),(303,p 0x3aeae5a9255324e610728d2c418820c2),(303,p 0x1d5d529492688e73091c318818c2)] ?_
  decide +kernel

theorem step3127 : Forces 15 137 10 [1,7,0,0,6,0,9,0,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(723,p 0x3aeba6a925ca41c992628f34518828c2),(120,p 0x3aeae5a9254941c88e628d2c518828c2),(241,p 0x3acaa52924c941c78e628b24318818c2),(121,p 0x3abaa52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step3128 : Forces 15 137 10 [1,7,0,0,6,0,0,9,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(529,p 0x3aeba62922d482a992628f34518828c2),(295,p 0x3aeba62922d482a992628d34518828c2),(58,p 0x3aeb25a92294826890628d2c518828c2),(118,p 0x1d65529492268c628b1c318818c2),(59,p 0x1d5d529492268c628b1c318818c2),(117,p 0x757294a2268c628b1c318818c2),(118,p 0x757294a2268c62891c318818c2)] ?_
  decide +kernel

theorem step3129 : Forces 15 137 10 [1,7,0,0,6,0,0,0,4,9,0,0,3,2] [] Required := by
  refine priced 10001 [(111,p 0x3ae9cb50e5a4baea94628f3c618830c2),(111,p 0x3ae9cb50e5a4baaa92628f34618830c2),(222,p 0x3ae9cb50e5a4baa992628f34518828c2),(334,p 0x3ae9cb50c5a4baa990628f34518828c2),(444,p 0x74b5ac9a268c628b1c318818c2),(334,p 0x739c18c6)] ?_
  decide +kernel

theorem step3130 : Forces 15 137 10 [1,7,0,0,6,0,0,0,4,0,9,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x3a731674e524baa992628f34518828c2),(555,p 0x3a73165cb524aa698e628d2c418820c2)] ?_
  decide +kernel

theorem step3131 : Forces 15 137 10 [1,7,0,0,6,0,0,0,4,0,0,9,3,2] [] Required := by
  refine priced 9999 [(588,p 0x1d74e524baa992628f34518828c2),(294,p 0x1d5ca524aa688e628d2c418820c2),(294,p 0x1954a5249a278c628b24318818c2),(295,p 0x1754a5249a278c628b1c318818c2)] ?_
  decide +kernel

theorem step1678 : Forces 15 137 9 [1,7,0,0,6,0,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step3123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3124⟩, step3125⟩, True.intro⟩, step3126⟩, step3127⟩, step3128⟩, True.intro⟩, step3129⟩, step3130⟩, step3131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1126 : Forces 15 137 8 [1,7,0,0,6,0,0,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step1678
  decide +kernel

theorem step1127 : Forces 15 137 8 [1,0,7,0,6,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0x75d74e524baea92628f1c831a3082),(741,p 0x75d5cb524aa688e628b1483122082),(370,p 0x1d5d529492679a318a10840e1882)] ?_
  decide +kernel

theorem step1128 : Forces 15 137 8 [1,0,0,7,6,0,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 1000002 [(408,p 0x75d74e524eaea94628931079a3082),(19176,p 0x75d74e524baaa92628731069a3082),(24072,p 0x75d74e524baa99062873106962882),(7344,p 0x75d5cb524aaa98e62873105962882),(31415,p 0x75d5cb524aaa98e62863105922082),(33048,p 0x75d5cb524aa688e62863105922082),(6528,p 0xe630a94a4933c631838a1082),(24480,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1129 : Forces 15 137 8 [1,0,0,0,6,7,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(108,p 0x75d74e524eaa51cc24e51e79a3082),(215,p 0x75d74e524baa51cc24e51e79a3082),(107,p 0x75d74e524baa51cc24e51e69a3082),(645,p 0x75d5cb524aa641cc1ce51a4922082),(215,p 0x3abaa52924d11ce61238e1882)] ?_
  decide +kernel

theorem step1130 : Forces 15 137 8 [1,0,0,0,6,0,7,0,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(178,p 0x75d74e524b94839324c51e69a3082),(44,p 0x75d74e524b94839324c51e6962882),(534,p 0x75d74c524b94839324c51e6962882),(44,p 0x75d5cb524a92838f1cc5165922082),(133,p 0x75d5ca524992838f1cc51658e1882),(223,p 0x75754a524990838d18c51638e1882),(88,p 0x75754a524990838d18c51238e1882),(178,p 0x38a1082)] ?_
  decide +kernel

theorem step1131 : Forces 15 137 8 [1,0,0,0,6,0,0,7,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(223,p 0x75d74e52472905d524c52269a3082),(168,p 0x75d74d5245a9055324c51a6962882),(56,p 0x75d64b5245a9055324c51a5962882),(559,p 0x75d5cb52452904d31cc51a5922082),(55,p 0x75954a52452904cd18c51648e1882),(168,p 0x3abaa529244d18c51648e1882),(112,p 0xeaea94a49118c61238e1882),(112,p 0xa1082)] ?_
  decide +kernel

theorem step1132 : Forces 15 137 8 [1,0,0,0,6,0,0,0,4,7,0,0,3,2] [] Required := by
  refine priced 10000 [(109,p 0x75d396a1cb49755524c51e79a3082),(465,p 0x75d396a1cb49755524c51e6962882),(109,p 0x75d396a1cb4955551cc51e6962882),(27,p 0x75d396a1cb4955531cc51e6962882),(205,p 0x7572d6a16b4954cf18c5164922082),(55,p 0xe96b5954cf18c51648e1882),(205,p 0xe96b5953cf18c51648e1882),(27,p 0xe96b58f1cc61248e1882)] ?_
  decide +kernel

theorem step1133 : Forces 15 137 8 [1,0,0,0,6,0,0,0,4,0,7,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x74e62ce9ca4975d324c51e69a3082),(69,p 0x74e62cb96a4954d31cc51a5922082),(208,p 0x74e62cb96a4954d11cc51a5922082),(139,p 0x74e62cb96a4954d11cc51a4922082),(278,p 0x74e62cb96a4954d11cc5164922082),(70,p 0x74e62cb96a4954d11cc51648e1882),(69,p 0x74e62cb96a4954cf1cc51648e1882)] ?_
  decide +kernel

theorem step1134 : Forces 15 137 8 [1,0,0,0,6,0,0,0,4,0,0,7,3,2] [] Required := by
  refine priced 9998 [(309,p 0x3ae9ca49755324c51e6962882),(206,p 0x3ae9ca49555324c51e6962882),(413,p 0x3ab96a4954d11cc51a4922082),(515,p 0x32a94a49344f18c51648e1882),(103,p 0x2a52924cf18c61238a1082),(103,p 0x52944cf18c61238a1082),(104,p 0x529444f18c61238a1082)] ?_
  decide +kernel

theorem step587 : Forces 15 137 7 [1,0,0,0,6,0,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1126⟩, step1127⟩, step1128⟩, True.intro⟩, step1129⟩, step1130⟩, step1131⟩, True.intro⟩, step1132⟩, step1133⟩, step1134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step588 : Forces 15 137 7 [1,0,0,0,0,6,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(108,p 0xebae9ca49d54a39899e79a3082),(215,p 0xebae9ca49754a39899e79a3082),(107,p 0xebae9ca49754a39899e69a3082),(645,p 0xebab96a4954c839879a4922082),(215,p 0xeaea94a49344739869238e1882)] ?_
  decide +kernel

end Pure15L137
