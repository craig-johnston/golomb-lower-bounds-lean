import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7634 : Forces 15 137 11 [1,6,0,0,0,0,8,0,4,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524b94839344f34518828c2),(2,p 0x1d5cb524a9283913cd24418820c2),(2,p 0x1754a524990838f3491c318818c2)] ?_
  decide +kernel

theorem step7635 : Forces 15 137 11 [1,6,10,0,0,0,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(750,p 0xeb25a9254941c89e58a41842082102),(500,p 0xeae5a924c941c79e58841842082102),(83,p 0xbaa52924c941c79a58841842082102),(667,p 0x2ea94a49321071e6922106),(83,p 0x2ea94a49321071e5922106),(167,p 0xbaa529221081e5922106),(750,p 0x2ea94a4884207962108)] ?_
  decide +kernel

theorem step16744 : Forces 15 137 12 [1,6,0,10,0,0,8,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step16745 : Forces 15 137 12 [1,6,11,10,0,0,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 10000 [(528,p 0x75d31492a520e4cf1ca40c51852882942),(117,p 0x7572d492a4a0e44f18a40a51852882942),(176,p 0x1d5cb524a9283913c62902946),(88,p 0xeae5a9254941c89e3148),(117,p 0xeae5a9254941c79e3148),(176,p 0xeae5a9254941c79a2948),(499,p 0x2ea94a49321071e314a),(176,p 0x2ea94a49321071e294a)] ?_
  decide +kernel

theorem step35101 : Forces 15 137 14 [1,6,0,10,11,0,8,0,4,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step35102 : Forces 15 137 14 [1,6,13,10,11,0,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x7572d492a4a0e4473143188)] ?_
  decide +kernel

theorem step35103 : Forces 15 137 14 [1,6,0,10,11,13,8,0,4,0,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step35104 : Forces 15 137 14 [1,6,0,10,11,0,8,13,4,0,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step35105 : Forces 15 137 14 [1,6,0,10,11,0,8,0,4,13,0,9,3,2] [] Required := by
  refine priced 9997 [(833,p 0x3a72d439692a520e4c8314398834518828c2),(1250,p 0x12840631818c6),(417,p 0x631818c6)] ?_
  decide +kernel

theorem step35106 : Forces 15 137 14 [1,6,0,10,11,0,8,0,4,0,13,9,3,2] [] Required := by
  refine priced 1000000 [(11905,p 0x1d39492e520e549314398834618830c2),(23809,p 0x1d39492e520e549314398834518828c2),(11905,p 0x1d39492e520e4c9314398834518828c2),(47619,p 0x172d492a4a0e44731431882c418820c2),(11905,p 0xb96a495250722398a2c418820c2),(11905,p 0xa94a49325071e318a24318818c2),(11904,p 0xa94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step28410 : Forces 15 137 13 [1,6,0,10,11,0,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step35101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35102⟩, True.intro⟩, True.intro⟩, step35103⟩, True.intro⟩, step35104⟩, True.intro⟩, step35105⟩, step35106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16746 : Forces 15 137 12 [1,6,0,10,11,0,8,0,4,0,0,9,3,2] [] Required := by
  refine advance 11 13 ?_ step28410
  decide +kernel

theorem step35107 : Forces 15 137 14 [1,6,0,10,0,11,8,0,4,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35108 : Forces 15 137 14 [1,6,13,10,0,11,8,0,4,0,0,9,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step40282 : Forces 15 137 16 [1,6,0,10,13,11,8,0,4,0,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step40283 : Forces 15 137 16 [1,6,15,10,13,11,8,0,4,0,0,9,3,2] [] Required := by
  refine collision 0 4 4 7 32 ?_
  decide +kernel

theorem step40284 : Forces 15 137 16 [1,6,0,10,13,11,8,15,4,0,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step40285 : Forces 15 137 16 [1,6,0,10,13,11,8,0,4,15,0,9,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step40286 : Forces 15 137 16 [1,6,0,10,13,11,8,0,4,0,15,9,3,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step38353 : Forces 15 137 15 [1,6,0,10,13,11,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step40282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40284⟩, True.intro⟩, step40285⟩, step40286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35109 : Forces 15 137 14 [1,6,0,10,13,11,8,0,4,0,0,9,3,2] [] Required := by
  refine advance 11 14 ?_ step38353
  decide +kernel

theorem step35110 : Forces 15 137 14 [1,6,0,10,0,11,8,13,4,0,0,9,3,2] [] Required := by
  refine priced 10003 [(323,p 0x3ae9ca48b520528e294626414834618830c2),(967,p 0xeae5a9229481e314824418820c2),(323,p 0xa94a48529418c6)] ?_
  decide +kernel

theorem step35111 : Forces 15 137 14 [1,6,0,10,0,11,8,0,4,13,0,9,3,2] [] Required := by
  refine priced 9999 [(448,p 0x3a72d439692e520e290626394834518828c2),(298,p 0x3a72d439692a520e250622394834518828c2),(597,p 0x16b589420294a1c318818c2),(747,p 0x10840529418c6)] ?_
  decide +kernel

theorem step35112 : Forces 15 137 14 [1,6,0,10,0,11,8,0,4,0,13,9,3,2] [] Required := by
  refine priced 10003 [(124,p 0x1d39492e520e25061e394834518828c2),(62,p 0x1d39492e520e25061e39482c418820c2),(125,p 0x1d39492a4a0e25061e39482c418820c2),(1242,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28411 : Forces 15 137 13 [1,6,0,10,0,11,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step35107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35108⟩, True.intro⟩, step35109⟩, True.intro⟩, True.intro⟩, step35110⟩, True.intro⟩, step35111⟩, step35112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16747 : Forces 15 137 12 [1,6,0,10,0,11,8,0,4,0,0,9,3,2] [] Required := by
  refine advance 11 13 ?_ step28411
  decide +kernel

theorem step16748 : Forces 15 137 12 [1,6,0,10,0,0,8,11,4,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x2e529434529418c6)] ?_
  decide +kernel

theorem step16749 : Forces 15 137 12 [1,6,0,10,0,0,8,0,4,11,0,9,3,2] [] Required := by
  refine priced 10000 [(714,p 0x74e5a872d25ca41caa6394834518828c2),(715,p 0x16b589420796294824318818c2)] ?_
  decide +kernel

theorem step16750 : Forces 15 137 12 [1,6,0,10,0,0,8,0,4,0,11,9,3,2] [] Required := by
  refine priced 1000000 [(11905,p 0x3a72925ca41caa6394834618830c2),(23809,p 0x3a72925ca41caa6394834518828c2),(11905,p 0x3a72925ca41c9a6394834518828c2),(47619,p 0x2e5a9254941c89e31482c418820c2),(11905,p 0x2e5a9254941c89e29482c418820c2),(11905,p 0x2a52924c941c79a294824318818c2),(11904,p 0xa94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step7636 : Forces 15 137 11 [1,6,0,10,0,0,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step16744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16745⟩, True.intro⟩, step16746⟩, step16747⟩, True.intro⟩, step16748⟩, True.intro⟩, step16749⟩, step16750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16751 : Forces 15 137 12 [1,6,0,0,10,0,8,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step16752 : Forces 15 137 12 [1,6,11,0,10,0,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 9999 [(588,p 0x75d39492e520e4c931478c41852082902),(1177,p 0x1954a524990838f18c5162106)] ?_
  decide +kernel

theorem step35113 : Forces 15 137 14 [1,6,0,11,10,0,8,0,4,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step35114 : Forces 15 137 14 [1,6,13,11,10,0,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x7572d492a4a0e4473143188)] ?_
  decide +kernel

theorem step35115 : Forces 15 137 14 [1,6,0,11,10,13,8,0,4,0,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step35116 : Forces 15 137 14 [1,6,0,11,10,0,8,13,4,0,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step35117 : Forces 15 137 14 [1,6,0,11,10,0,8,0,4,13,0,9,3,2] [] Required := by
  refine priced 9997 [(833,p 0x3a72d439692a520e4c8314398834518828c2),(1250,p 0x12840631818c6),(417,p 0x631818c6)] ?_
  decide +kernel

theorem step35118 : Forces 15 137 14 [1,6,0,11,10,0,8,0,4,0,13,9,3,2] [] Required := by
  refine priced 1000000 [(11905,p 0x1d39492e520e549314398834618830c2),(23809,p 0x1d39492e520e549314398834518828c2),(11905,p 0x1d39492e520e4c9314398834518828c2),(47619,p 0x172d492a4a0e44731431882c418820c2),(11905,p 0xb96a495250722398a2c418820c2),(11905,p 0xa94a49325071e318a24318818c2),(11904,p 0xa94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step28412 : Forces 15 137 13 [1,6,0,11,10,0,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step35113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35114⟩, True.intro⟩, True.intro⟩, step35115⟩, True.intro⟩, step35116⟩, True.intro⟩, step35117⟩, step35118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16753 : Forces 15 137 12 [1,6,0,11,10,0,8,0,4,0,0,9,3,2] [] Required := by
  refine advance 11 13 ?_ step28412
  decide +kernel

theorem step16754 : Forces 15 137 12 [1,6,0,0,10,11,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 9998 [(288,p 0x75d39492e520e29061282913c618830c2),(216,p 0x75d39492e520e250612828f34518828c2),(143,p 0x75d39492a520e250612828f34518828c2),(504,p 0x1b54a524992838b24318818c2),(216,p 0x5d529491284091c318818c2)] ?_
  decide +kernel

theorem step16755 : Forces 15 137 12 [1,6,0,0,10,0,8,11,4,0,0,9,3,2] [] Required := by
  refine priced 10001 [(539,p 0x75d394916a40a51c992628f2c518828c2),(120,p 0x3ab94a48a52098e628d24318818c2),(1137,p 0x1954a52478c628b24318818c2),(120,p 0x2ea94a48f18c51618c6),(479,p 0x2108)] ?_
  decide +kernel

theorem step16756 : Forces 15 137 12 [1,6,0,0,10,0,8,0,4,11,0,9,3,2] [] Required := by
  refine priced 10003 [(370,p 0x74e5a872d25ca41ca92628f34518828c2),(371,p 0x74e5a872d25ca41c990628d2c518828c2),(370,p 0x5ad64c841c68c628b1c318818c2),(370,p 0x4a1018c61218c6),(1482,p 0x18c61218c6)] ?_
  decide +kernel

theorem step16757 : Forces 15 137 12 [1,6,0,0,10,0,8,0,4,0,11,9,3,2] [] Required := by
  refine priced 1000001 [(11905,p 0x3a72925ca41ca92628f34618830c2),(23809,p 0x3a72925ca41ca92628f34518828c2),(11905,p 0x3a72925ca41c992628f34518828c2),(47619,p 0x2e5a9254941c88e628d2c418820c2),(11905,p 0x2e5a9254941c88e628b2c418820c2),(11905,p 0x2a52924c941c78c628b24318818c2),(11904,p 0x2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step7637 : Forces 15 137 11 [1,6,0,0,10,0,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step16751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16752⟩, step16753⟩, True.intro⟩, step16754⟩, True.intro⟩, step16755⟩, True.intro⟩, step16756⟩, step16757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16758 : Forces 15 137 12 [1,6,0,0,0,10,8,0,4,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step16759 : Forces 15 137 12 [1,6,11,0,0,10,8,0,4,0,0,9,3,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step35119 : Forces 15 137 14 [1,6,0,11,0,10,8,0,4,0,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step35120 : Forces 15 137 14 [1,6,13,11,0,10,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 10002 [(476,p 0x7572d492a4a0e21061e3148),(953,p 0x3ab94a49325071e3148),(476,p 0xbaa52924c841c314a),(1905,p 0x2ea94a488420294a)] ?_
  decide +kernel

theorem step40287 : Forces 15 137 16 [1,6,0,11,13,10,8,0,4,0,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step40288 : Forces 15 137 16 [1,6,15,11,13,10,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 9996 [(444,p 0x1d74e524b94838a4184a0a),(667,p 0xeae5a9254941c420c),(222,p 0x5d5294926420e)] ?_
  decide +kernel

theorem step40289 : Forces 15 137 16 [1,6,0,11,13,10,8,15,4,0,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step40290 : Forces 15 137 16 [1,6,0,11,13,10,8,0,4,15,0,9,3,2] [] Required := by
  refine priced 13 [(1,p 0x1d396a1cb497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step40291 : Forces 15 137 16 [1,6,0,11,13,10,8,0,4,0,15,9,3,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step38354 : Forces 15 137 15 [1,6,0,11,13,10,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step40287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40289⟩, True.intro⟩, step40290⟩, step40291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35121 : Forces 15 137 14 [1,6,0,11,13,10,8,0,4,0,0,9,3,2] [] Required := by
  refine advance 11 14 ?_ step38354
  decide +kernel

theorem step35122 : Forces 15 137 14 [1,6,0,11,0,10,8,13,4,0,0,9,3,2] [] Required := by
  refine priced 10003 [(323,p 0x3ae9ca48b520528e294626414834618830c2),(967,p 0xeae5a9229481e314824418820c2),(323,p 0xa94a48529418c6)] ?_
  decide +kernel

theorem step35123 : Forces 15 137 14 [1,6,0,11,0,10,8,0,4,13,0,9,3,2] [] Required := by
  refine priced 9999 [(448,p 0x3a72d439692e520e290626394834518828c2),(298,p 0x3a72d439692a520e250622394834518828c2),(597,p 0x16b589420294a1c318818c2),(747,p 0x10840529418c6)] ?_
  decide +kernel

theorem step35124 : Forces 15 137 14 [1,6,0,11,0,10,8,0,4,0,13,9,3,2] [] Required := by
  refine priced 10003 [(124,p 0x1d39492e520e25061e394834518828c2),(62,p 0x1d39492e520e25061e39482c418820c2),(125,p 0x1d39492a4a0e25061e39482c418820c2),(1242,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28413 : Forces 15 137 13 [1,6,0,11,0,10,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step35119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35120⟩, True.intro⟩, step35121⟩, True.intro⟩, True.intro⟩, step35122⟩, True.intro⟩, step35123⟩, step35124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16760 : Forces 15 137 12 [1,6,0,11,0,10,8,0,4,0,0,9,3,2] [] Required := by
  refine advance 11 13 ?_ step28413
  decide +kernel

theorem step16761 : Forces 15 137 12 [1,6,0,0,11,10,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 10004 [(667,p 0x75d39492a520e250612828f34518828c2),(333,p 0x1d54a524992838b24318818c2),(667,p 0x1754a524990838b1c318818c2),(333,p 0x2108)] ?_
  decide +kernel

theorem step16762 : Forces 15 137 12 [1,6,0,0,0,10,8,11,4,0,0,9,3,2] [] Required := by
  refine priced 1000001 [(11905,p 0x75d394916a40a51c528c4cf34618830c2),(23809,p 0x75d394916a40a51c528c4cf34518828c2),(11905,p 0x3ae9ca48b520528e4cf34518828c2),(47619,p 0x1d5cb52452903cd2c418820c2),(11905,p 0x1d5cb52452903cb2c418820c2),(11905,p 0xbaa529234b24318818c2),(11904,p 0xbaa52923491c318818c2)] ?_
  decide +kernel

theorem step16763 : Forces 15 137 12 [1,6,0,0,0,10,8,0,4,11,0,9,3,2] [] Required := by
  refine priced 10001 [(625,p 0x74e5a872d25ca41c520c4cf34518828c2),(937,p 0xb5ac4a102c91c318818c2),(1,p 0x16b58942059218c6),(625,p 0x16b58842059218c6),(312,p 0xb5ac59218c6),(625,p 0x162108)] ?_
  decide +kernel

theorem step16764 : Forces 15 137 12 [1,6,0,0,0,10,8,0,4,0,11,9,3,2] [] Required := by
  refine priced 1000001 [(11905,p 0x3a72925ca41c520c4cf34618830c2),(23809,p 0x3a72925ca41c520c4cf34518828c2),(11905,p 0x3a72925ca41c4a0c4cf34518828c2),(47619,p 0x2e5a9254941c420c3cd2c418820c2),(11905,p 0x2e5a9254941c420c3cb2c418820c2),(11905,p 0x152949264a0e34b24318818c2),(11904,p 0x15294926420e3491c318818c2)] ?_
  decide +kernel

theorem step7638 : Forces 15 137 11 [1,6,0,0,0,10,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step16758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16759⟩, step16760⟩, step16761⟩, True.intro⟩, True.intro⟩, step16762⟩, True.intro⟩, step16763⟩, step16764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7639 : Forces 15 137 11 [1,6,0,0,0,0,8,10,4,0,0,9,3,2] [] Required := by
  refine collision 7 9 11 14 14 ?_
  decide +kernel

theorem step7640 : Forces 15 137 11 [1,6,0,0,0,0,8,0,4,10,0,9,3,2] [] Required := by
  refine collision 8 10 11 14 14 ?_
  decide +kernel

theorem step7641 : Forces 15 137 11 [1,6,0,0,0,0,8,0,4,0,10,9,3,2] [] Required := by
  refine priced 10000 [(157,p 0x74e524b9483934cf2c518828c2),(217,p 0x74d524a94839344f2c418820c2),(571,p 0x64b52499283913cd2c418820c2),(59,p 0x64b524992838f3cd2c418820c2),(236,p 0x5ca524992838f3cb24318818c2),(335,p 0x5ca524992838f3cb1c318818c2),(236,p 0x5ca524992838f2cb1c318818c2)] ?_
  decide +kernel

theorem step3104 : Forces 15 137 10 [1,6,0,0,0,0,8,0,4,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step7634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7635⟩, step7636⟩, step7637⟩, step7638⟩, True.intro⟩, step7639⟩, True.intro⟩, step7640⟩, step7641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3105 : Forces 15 137 10 [1,6,0,0,0,0,0,8,4,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c5245a9055344f34518828c2),(2,p 0x75d5cb52452904d13cd24418820c2),(2,p 0x3abaa529244f3491c318818c2)] ?_
  decide +kernel

theorem step3106 : Forces 15 137 10 [1,6,9,0,0,0,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(253,p 0x3aeba729231482eaa678c41862083102),(253,p 0x3aeb25a922d482a9a268a41852082902),(253,p 0x3aeae5a9229482699e68a41842082102),(380,p 0x3aeae5a9229482689e58a41842082102),(380,p 0x1d5d529491e69a2108)] ?_
  decide +kernel

theorem step3107 : Forces 15 137 10 [1,6,0,9,0,0,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 10004 [(286,p 0x3aeba729235482eaa6494834618830c2),(190,p 0x3aeae5a9229482a99e31482c418820c2),(286,p 0x3aeae5a9229482689e31482c418820c2),(381,p 0x3aeae5a9229482689a31482c418820c2),(95,p 0x3abaa529229482679a294824318818c2),(191,p 0x3abaa52923cd2c529018c6)] ?_
  decide +kernel

theorem step7642 : Forces 15 137 11 [1,6,0,0,9,0,0,8,4,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a990628f34518828c2),(2,p 0x3aeae5a9229482688e628d24418820c2),(2,p 0x1d5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step16765 : Forces 15 137 12 [1,6,10,0,9,0,0,8,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154c831478c41852082902),(2,p 0x1d7572d4914a41344731468841842082102),(2,p 0xeaea94a4913c63142108)] ?_
  decide +kernel

theorem step16766 : Forces 15 137 12 [1,6,10,11,9,0,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a99062873103186),(2,p 0x1d7572d4914a4134473143188),(2,p 0x75754a52489e318a)] ?_
  decide +kernel

theorem step16767 : Forces 15 137 12 [1,6,10,0,9,11,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xebae9ca48b520b94730939478c41862083102),(641,p 0xebab96a48a520992730739468a41842082102),(512,p 0xeaea94a48739c2108)] ?_
  decide +kernel

theorem step16768 : Forces 15 137 12 [1,6,10,0,9,0,11,8,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(165,p 0xebae9ca48b5205a8e4c931478c41852082902),(579,p 0xebac96a48b520528e4c831468a41852082902),(413,p 0x75d5cb524529044731458a41842082102),(496,p 0x3abaa52923c63142108)] ?_
  decide +kernel

theorem step16769 : Forces 15 137 12 [1,6,10,0,9,0,0,8,4,11,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0xeba72d4396918b41754931478c41862083102),(953,p 0xeae5ad44cd18c5162106),(476,p 0xd96b58f3463142108),(476,p 0x5ad63c63182108)] ?_
  decide +kernel

theorem step16770 : Forces 15 137 12 [1,6,10,0,9,0,0,8,4,0,11,0,3,2] [] Required := by
  refine priced 17 [(1,p 0xe9cc59d354916a4154c931468c41852082902),(1,p 0xe9cc5972d4914a4134c731468a41842082102)] ?_
  decide +kernel

theorem step16771 : Forces 15 137 12 [1,6,10,0,9,0,0,8,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7643 : Forces 15 137 11 [1,6,10,0,9,0,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16766⟩, True.intro⟩, step16767⟩, step16768⟩, True.intro⟩, True.intro⟩, step16769⟩, step16770⟩, step16771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7644 : Forces 15 137 11 [1,6,0,10,9,0,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x1d75d39491ca417549314498834618830c2),(345,p 0x1d7572d4914a4154c731431882c518828c2),(172,p 0x1d7572d4914a41344731431882c518828c2),(172,p 0x1d7572d4914a41344731431882c418820c2)] ?_
  decide +kernel

theorem step7645 : Forces 15 137 11 [1,6,0,0,9,10,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 10005 [(130,p 0x1d75d39491ca41728e612729134618830c2),(260,p 0x1d75d394918a41528e612728f34618830c2),(649,p 0x1d7572d4914a41324e60e728d2c418820c2),(130,p 0x75754a52488e73091c318818c2),(130,p 0x1d5d529490e73891c318818c2)] ?_
  decide +kernel

theorem step7646 : Forces 15 137 11 [1,6,0,0,9,0,10,8,4,0,0,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x1d75d394916a40b51c992628f34518828c2),(454,p 0x1d7572d4914a40a51c990628d2c518828c2),(455,p 0x75954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step7647 : Forces 15 137 11 [1,6,0,0,9,0,0,8,4,10,0,0,3,2] [] Required := by
  refine priced 10000 [(339,p 0x1d74e5a872d239682ea94629334618830c2),(339,p 0x1d74e5a862d22d682a990628f34518828c2),(169,p 0x1d2d6b2668c628b24318818c2),(170,p 0x1d2d6b2268c628b1c318818c2),(169,p 0x74b5ac88c630b1c318818c2)] ?_
  decide +kernel

theorem step7648 : Forces 15 137 11 [1,6,0,0,9,0,0,8,4,0,10,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x1d398b3a72922d482a992628f34518828c2),(555,p 0x1d398b2e5a9229482698e628d2c418820c2)] ?_
  decide +kernel

theorem step7649 : Forces 15 137 11 [1,6,0,0,9,0,0,8,4,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50f18c61218c6)] ?_
  decide +kernel

theorem step3108 : Forces 15 137 10 [1,6,0,0,9,0,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7643⟩, step7644⟩, True.intro⟩, step7645⟩, step7646⟩, True.intro⟩, True.intro⟩, step7647⟩, step7648⟩, step7649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3109 : Forces 15 137 10 [1,6,0,0,0,9,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(326,p 0x3aeba729231482a51cc4cf34618830c2),(109,p 0x3aeba6a922d482a51cc4cf34618830c2),(108,p 0x3aeae5a9229482649cc3cd34418820c2),(544,p 0x3aeae5a9229482649cc3cd24418820c2),(217,p 0x75754a52439ce3491c318818c2)] ?_
  decide +kernel

theorem step3110 : Forces 15 137 10 [1,6,0,0,0,0,9,8,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(485,p 0x3aeba62922d4814a3934cf2c518828c2),(98,p 0x3aeb25a922d4814a39344d2c518828c2),(388,p 0x3aeae5a92294814a3933cd2c418820c2),(194,p 0x1d7572d4914a4113cb24418820c2),(97,p 0xeb2a94a48f34b1c318818c2),(194,p 0xeaea94a48f2cb1c318818c2)] ?_
  decide +kernel

theorem step3111 : Forces 15 137 10 [1,6,0,0,0,0,0,8,4,9,0,0,3,2] [] Required := by
  refine priced 10000 [(42,p 0x3ae9cb50e5a472d05d54d134618830c2),(464,p 0x3ae9cb50e5a462d05d54d134618830c2),(85,p 0x3ae9cb50c5a45ad055344d2c518828c2),(337,p 0xeb25ad44cf34b24418820c2),(85,p 0x3a5ad644f34b1c318818c2),(84,p 0x3a5ad644f3491c318818c2),(84,p 0x3a5ad644d2c91c318818c2),(127,p 0x3a5ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step3112 : Forces 15 137 10 [1,6,0,0,0,0,0,8,4,0,9,0,3,2] [] Required := by
  refine priced 9998 [(207,p 0x3a731674e52472905d54d134618830c2),(104,p 0x3a731664b5245a9055344d2c518828c2),(259,p 0x3a731664b5245a904d344d2c418820c2),(259,p 0x3a73165cb52452904d13cd2c418820c2),(207,p 0x3a73165cb52452904d13cd24418820c2),(259,p 0x3a73165cb52452904d134b24418820c2),(156,p 0x34529418c6)] ?_
  decide +kernel

theorem step3113 : Forces 15 137 10 [1,6,0,0,0,0,0,8,4,0,0,9,3,2] [] Required := by
  refine collision 7 9 11 13 12 ?_
  decide +kernel

theorem step1674 : Forces 15 137 9 [1,6,0,0,0,0,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step3105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3106⟩, step3107⟩, step3108⟩, step3109⟩, step3110⟩, True.intro⟩, True.intro⟩, step3111⟩, step3112⟩, step3113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1675 : Forces 15 137 9 [1,6,0,0,0,0,0,0,4,8,0,0,3,2] [] Required := by
  refine priced 10000 [(130,p 0x75d396a1cb4975d54cf34618830c2),(649,p 0x75d396a1ab49755544f34518828c2),(130,p 0x3ab96b51544f34b24418820c2),(130,p 0xe96b59344f34b1c318818c2),(260,p 0x1ac6113cd2c91c318818c2),(130,p 0x39ce)] ?_
  decide +kernel

theorem step1676 : Forces 15 137 9 [1,6,0,0,0,0,0,0,4,0,8,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x74e62ce9ca4975d34cf34618830c2),(416,p 0x74e62cb96a4954d13cd24418820c2),(417,p 0x74e62cb96a4954d13cb24418820c2),(417,p 0x294a)] ?_
  decide +kernel

theorem step3114 : Forces 15 137 10 [1,6,0,0,0,0,0,0,4,0,0,8,3,2] [9] Required := by
  refine priced 58 [(4,p 0x3ae98a49755344f34518828c2),(2,p 0x3ab96a4954d13cd24418820c2),(2,p 0x2ea94a49344f3491c318818c2)] ?_
  decide +kernel

theorem step3115 : Forces 15 137 10 [1,6,9,0,0,0,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b5ca5249a279a58841842082102),(1428,p 0x1954a52499e79a2108),(1429,p 0x1754a52499e6962108)] ?_
  decide +kernel

end Pure15L137
