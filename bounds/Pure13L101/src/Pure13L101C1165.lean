import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7425 : Forces 13 101 7 [1,0,0,0,3,0,5,4,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312812939320c51e5962882),(1,p 0x1965925281293911cc51a4922082),(1,p 0xcb2992940f18c51638e1882)] ?_
  decide +kernel

theorem step36114 : Forces 13 101 9 [1,6,0,0,3,0,5,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step136637 : Forces 13 101 11 [1,6,8,0,3,0,5,4,0,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step136638 : Forces 13 101 11 [1,6,8,10,3,0,5,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c83143988),(1,p 0x6596494a04a4e4473143188),(1,p 0x1965325281e318a)] ?_
  decide +kernel

theorem step136639 : Forces 13 101 11 [1,6,8,0,3,10,5,4,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step136640 : Forces 13 101 11 [1,6,8,0,3,0,5,4,10,0,0,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step213379 : Forces 13 101 12 [1,6,8,0,3,0,5,4,0,10,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step213380 : Forces 13 101 12 [1,6,8,11,3,0,5,4,0,10,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213381 : Forces 13 101 12 [1,6,8,0,3,11,5,4,0,10,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step213382 : Forces 13 101 12 [1,6,8,0,3,0,5,4,11,10,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step306074 : Forces 13 101 13 [1,6,8,0,3,0,5,4,0,10,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step306075 : Forces 13 101 13 [1,6,8,12,3,0,5,4,0,10,11,2] [] Required := by
  refine collision 2 5 9 12 23 ?_
  decide +kernel

theorem step306076 : Forces 13 101 13 [1,6,8,0,3,12,5,4,0,10,11,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step306077 : Forces 13 101 13 [1,6,8,0,3,0,5,4,12,10,11,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step213383 : Forces 13 101 12 [1,6,8,0,3,0,5,4,0,10,11,2] [] Required := by
  refine splitGap ?_ step306074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306075⟩, True.intro⟩, step306076⟩, True.intro⟩, True.intro⟩, step306077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136641 : Forces 13 101 11 [1,6,8,0,3,0,5,4,0,10,0,2] [] Required := by
  refine splitGap ?_ step213379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213380⟩, True.intro⟩, step213381⟩, True.intro⟩, True.intro⟩, step213382⟩, True.intro⟩, step213383⟩, True.intro⟩
  decide +kernel

theorem step213384 : Forces 13 101 12 [1,6,8,0,3,0,5,4,0,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step213385 : Forces 13 101 12 [1,6,8,11,3,0,5,4,0,0,10,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step213386 : Forces 13 101 12 [1,6,8,0,3,11,5,4,0,0,10,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step213387 : Forces 13 101 12 [1,6,8,0,3,0,5,4,11,0,10,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step378878 : Forces 13 101 14 [1,6,8,0,3,0,5,4,0,11,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378879 : Forces 13 101 14 [1,6,8,13,3,0,5,4,0,11,10,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step378880 : Forces 13 101 14 [1,6,8,0,3,13,5,4,0,11,10,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step378881 : Forces 13 101 14 [1,6,8,0,3,0,5,4,13,11,10,2] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step306078 : Forces 13 101 13 [1,6,8,0,3,0,5,4,0,11,10,2] [] Required := by
  refine splitGap ?_ step378878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378879⟩, True.intro⟩, step378880⟩, True.intro⟩, True.intro⟩, step378881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213388 : Forces 13 101 12 [1,6,8,0,3,0,5,4,0,11,10,2] [] Required := by
  refine advance 10 12 ?_ step306078
  decide +kernel

theorem step136642 : Forces 13 101 11 [1,6,8,0,3,0,5,4,0,0,10,2] [] Required := by
  refine splitGap ?_ step213384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213385⟩, True.intro⟩, step213386⟩, True.intro⟩, True.intro⟩, step213387⟩, step213388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76535 : Forces 13 101 10 [1,6,8,0,3,0,5,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step136637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136638⟩, True.intro⟩, step136639⟩, True.intro⟩, True.intro⟩, step136640⟩, step136641⟩, step136642⟩, True.intro⟩
  decide +kernel

theorem step36115 : Forces 13 101 9 [1,6,8,0,3,0,5,4,0,0,0,2] [] Required := by
  refine advance 6 8 ?_ step76535
  decide +kernel

theorem step36116 : Forces 13 101 9 [1,6,0,8,3,0,5,4,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x65964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step36117 : Forces 13 101 9 [1,6,0,0,3,8,5,4,0,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x65964c4a0524e29261492913c718838c2),(476,p 0xcb2a92940b1c318818c2),(477,p 0x32c92948b1c318818c2),(952,p 0xcaa4a52)] ?_
  decide +kernel

theorem step36118 : Forces 13 101 9 [1,6,0,0,3,0,5,4,8,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step136643 : Forces 13 101 11 [1,6,0,0,3,0,5,4,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213389 : Forces 13 101 12 [1,6,10,0,3,0,5,4,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step213390 : Forces 13 101 12 [1,6,10,11,3,0,5,4,0,8,0,2] [] Required := by
  refine priced 8 [(1,p 0x3262d464a4a0524e4483143988)] ?_
  decide +kernel

theorem step213391 : Forces 13 101 12 [1,6,10,0,3,11,5,4,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step213392 : Forces 13 101 12 [1,6,10,0,3,0,5,4,11,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step306079 : Forces 13 101 13 [1,6,10,0,3,0,5,4,0,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step306080 : Forces 13 101 13 [1,6,10,12,3,0,5,4,0,8,11,2] [] Required := by
  refine priced 10003 [(714,p 0x64a4a04a4e4483143988),(715,p 0x64a4a04a4e4473143188)] ?_
  decide +kernel

theorem step306081 : Forces 13 101 13 [1,6,10,0,3,12,5,4,0,8,11,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step306082 : Forces 13 101 13 [1,6,10,0,3,0,5,4,12,8,11,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step213393 : Forces 13 101 12 [1,6,10,0,3,0,5,4,0,8,11,2] [] Required := by
  refine splitGap ?_ step306079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306080⟩, True.intro⟩, step306081⟩, True.intro⟩, True.intro⟩, step306082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136644 : Forces 13 101 11 [1,6,10,0,3,0,5,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step213389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213390⟩, True.intro⟩, step213391⟩, True.intro⟩, True.intro⟩, step213392⟩, True.intro⟩, step213393⟩, True.intro⟩
  decide +kernel

theorem step136645 : Forces 13 101 11 [1,6,0,10,3,0,5,4,0,8,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464c4a0624e549314418834518828c2),(689,p 0x3262d45ca4a0524e44831439882c518828c2),(173,p 0xc5ac20c6)] ?_
  decide +kernel

theorem step136646 : Forces 13 101 11 [1,6,0,0,3,10,5,4,0,8,0,2] [] Required := by
  refine priced 9998 [(93,p 0x3262d464c4a0624e312618929544818840c2),(185,p 0x3262d464c4a0624e312618929544718838c2),(92,p 0x3262d464c4a0524e292614929144718838c2),(1297,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step136647 : Forces 13 101 11 [1,6,0,0,3,0,5,4,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step213394 : Forces 13 101 12 [1,6,0,0,3,0,5,4,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213395 : Forces 13 101 12 [1,6,11,0,3,0,5,4,0,8,10,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step213396 : Forces 13 101 12 [1,6,0,11,3,0,5,4,0,8,10,2] [] Required := by
  refine priced 10003 [(526,p 0x64c4a0524e4c8314418834518828c2),(527,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step213397 : Forces 13 101 12 [1,6,0,0,3,11,5,4,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step213398 : Forces 13 101 12 [1,6,0,0,3,0,5,4,11,8,10,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step136648 : Forces 13 101 11 [1,6,0,0,3,0,5,4,0,8,10,2] [] Required := by
  refine splitGap ?_ step213394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213395⟩, step213396⟩, True.intro⟩, step213397⟩, True.intro⟩, True.intro⟩, step213398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76536 : Forces 13 101 10 [1,6,0,0,3,0,5,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step136643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136644⟩, step136645⟩, True.intro⟩, step136646⟩, True.intro⟩, True.intro⟩, step136647⟩, True.intro⟩, step136648⟩, True.intro⟩
  decide +kernel

theorem step36119 : Forces 13 101 9 [1,6,0,0,3,0,5,4,0,8,0,2] [] Required := by
  refine advance 6 8 ?_ step76536
  decide +kernel

theorem step213399 : Forces 13 101 12 [1,6,0,0,3,0,5,4,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step306083 : Forces 13 101 13 [1,6,11,0,3,0,5,4,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step306084 : Forces 13 101 13 [1,6,11,12,3,0,5,4,0,0,8,2] [] Required := by
  refine priced 8 [(1,p 0x1964a4a0524e4483143988)] ?_
  decide +kernel

theorem step306085 : Forces 13 101 13 [1,6,11,0,3,12,5,4,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step306086 : Forces 13 101 13 [1,6,11,0,3,0,5,4,12,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931488e41852082902),(277,p 0xc98a48c520628e4c931468c41852082902)] ?_
  decide +kernel

theorem step378882 : Forces 13 101 14 [1,6,11,0,3,0,5,4,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step419363 : Forces 13 101 15 [1,6,11,13,3,0,5,4,0,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step419364 : Forces 13 101 15 [1,6,11,13,3,14,5,4,0,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step419365 : Forces 13 101 15 [1,6,11,13,3,0,5,4,14,12,8,2] [] Required := by
  refine collision 0 5 8 11 34 ?_
  decide +kernel

theorem step378883 : Forces 13 101 14 [1,6,11,13,3,0,5,4,0,12,8,2] [] Required := by
  refine splitGap ?_ step419363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419364⟩, True.intro⟩, True.intro⟩, step419365⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378884 : Forces 13 101 14 [1,6,11,0,3,13,5,4,0,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step378885 : Forces 13 101 14 [1,6,11,0,3,0,5,4,13,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step306087 : Forces 13 101 13 [1,6,11,0,3,0,5,4,0,12,8,2] [] Required := by
  refine splitGap ?_ step378882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378883⟩, True.intro⟩, step378884⟩, True.intro⟩, True.intro⟩, step378885⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213400 : Forces 13 101 12 [1,6,11,0,3,0,5,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step306083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306084⟩, True.intro⟩, step306085⟩, True.intro⟩, True.intro⟩, step306086⟩, step306087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213401 : Forces 13 101 12 [1,6,0,11,3,0,5,4,0,0,8,2] [] Required := by
  refine priced 10003 [(526,p 0x1964c4a0524e4c8314418834518828c2),(527,p 0x1964a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step213402 : Forces 13 101 12 [1,6,0,0,3,11,5,4,0,0,8,2] [] Required := by
  refine priced 10006 [(127,p 0x1964c4a0624e31261892954c818840c2),(126,p 0x1964c4a0624e312616929344718838c2),(127,p 0x1964c4a0624e292612929344618830c2),(1266,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step213403 : Forces 13 101 12 [1,6,0,0,3,0,5,4,11,0,8,2] [] Required := by
  refine priced 10002 [(222,p 0x19314918a40c51c992629134518828c2),(445,p 0x19314918a40c51c99262912c518828c2),(222,p 0x19314916a40a51c99262912c518828c2)] ?_
  decide +kernel

theorem step306088 : Forces 13 101 13 [1,6,0,0,3,0,5,4,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step306089 : Forces 13 101 13 [1,6,12,0,3,0,5,4,0,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step378886 : Forces 13 101 14 [1,6,0,12,3,0,5,4,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378887 : Forces 13 101 14 [1,6,13,12,3,0,5,4,0,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step378888 : Forces 13 101 14 [1,6,0,12,3,13,5,4,0,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step378889 : Forces 13 101 14 [1,6,0,12,3,0,5,4,13,11,8,2] [] Required := by
  refine priced 11 [(1,p 0x4c831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step306090 : Forces 13 101 13 [1,6,0,12,3,0,5,4,0,11,8,2] [] Required := by
  refine splitGap ?_ step378886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378887⟩, True.intro⟩, True.intro⟩, step378888⟩, True.intro⟩, True.intro⟩, step378889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306091 : Forces 13 101 13 [1,6,0,0,3,12,5,4,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step306092 : Forces 13 101 13 [1,6,0,0,3,0,5,4,12,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step213404 : Forces 13 101 12 [1,6,0,0,3,0,5,4,0,11,8,2] [] Required := by
  refine splitGap ?_ step306088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306089⟩, step306090⟩, True.intro⟩, step306091⟩, True.intro⟩, True.intro⟩, step306092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136649 : Forces 13 101 11 [1,6,0,0,3,0,5,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step213399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213400⟩, step213401⟩, True.intro⟩, step213402⟩, True.intro⟩, True.intro⟩, step213403⟩, step213404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76537 : Forces 13 101 10 [1,6,0,0,3,0,5,4,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step136649
  decide +kernel

theorem step36120 : Forces 13 101 9 [1,6,0,0,3,0,5,4,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step76537
  decide +kernel

theorem step16155 : Forces 13 101 8 [1,6,0,0,3,0,5,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step36114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36115⟩, step36116⟩, True.intro⟩, step36117⟩, True.intro⟩, True.intro⟩, step36118⟩, step36119⟩, step36120⟩, True.intro⟩
  decide +kernel

theorem step7426 : Forces 13 101 7 [1,6,0,0,3,0,5,4,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step16155
  decide +kernel

theorem step16156 : Forces 13 101 8 [1,0,6,0,3,0,5,4,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f1483162882),(1,p 0xcb2c92940949c88e628d1083122082),(1,p 0x1965325281e318a14840e1882)] ?_
  decide +kernel

theorem step136650 : Forces 13 101 11 [1,7,6,0,3,0,5,4,0,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4c831478a41852082902),(1,p 0x6596494a04a4e44731468841842082102),(1,p 0x32ca64a503c63142908)] ?_
  decide +kernel

theorem step136651 : Forces 13 101 11 [1,7,6,10,3,0,5,4,0,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136652 : Forces 13 101 11 [1,7,6,0,3,10,5,4,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step136653 : Forces 13 101 11 [1,7,6,0,3,0,5,4,10,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step136654 : Forces 13 101 11 [1,7,6,0,3,0,5,4,0,10,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0xc98b515292812939120c5162906)] ?_
  decide +kernel

theorem step213405 : Forces 13 101 12 [1,7,6,0,3,0,5,4,0,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step213406 : Forces 13 101 12 [1,7,6,11,3,0,5,4,0,0,10,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step213407 : Forces 13 101 12 [1,7,6,0,3,11,5,4,0,0,10,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step213408 : Forces 13 101 12 [1,7,6,0,3,0,5,4,11,0,10,2] [] Required := by
  refine priced 9996 [(208,p 0xc98a48c520628e4c931488e41862083102),(625,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step438999 : Forces 13 101 16 [1,7,6,0,3,0,5,4,0,11,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step439000 : Forces 13 101 16 [1,7,6,15,3,0,5,4,0,11,10,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step439001 : Forces 13 101 16 [1,7,6,0,3,15,5,4,0,11,10,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step446932 : Forces 13 101 17 [1,7,6,0,3,0,5,4,15,11,10,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step446933 : Forces 13 101 17 [1,7,6,16,3,0,5,4,15,11,10,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step446934 : Forces 13 101 17 [1,7,6,0,3,16,5,4,15,11,10,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step439002 : Forces 13 101 16 [1,7,6,0,3,0,5,4,15,11,10,2] [] Required := by
  refine splitGap ?_ step446932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446933⟩, True.intro⟩, step446934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419366 : Forces 13 101 15 [1,7,6,0,3,0,5,4,0,11,10,2] [] Required := by
  refine splitGap ?_ step438999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439000⟩, True.intro⟩, step439001⟩, True.intro⟩, True.intro⟩, step439002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378890 : Forces 13 101 14 [1,7,6,0,3,0,5,4,0,11,10,2] [] Required := by
  refine advance 0 3 ?_ step419366
  decide +kernel

theorem step306093 : Forces 13 101 13 [1,7,6,0,3,0,5,4,0,11,10,2] [] Required := by
  refine advance 1 3 ?_ step378890
  decide +kernel

theorem step213409 : Forces 13 101 12 [1,7,6,0,3,0,5,4,0,11,10,2] [] Required := by
  refine advance 10 12 ?_ step306093
  decide +kernel

theorem step136655 : Forces 13 101 11 [1,7,6,0,3,0,5,4,0,0,10,2] [] Required := by
  refine splitGap ?_ step213405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213406⟩, True.intro⟩, step213407⟩, True.intro⟩, True.intro⟩, step213408⟩, step213409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76538 : Forces 13 101 10 [1,7,6,0,3,0,5,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step136650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136651⟩, True.intro⟩, step136652⟩, True.intro⟩, True.intro⟩, step136653⟩, step136654⟩, step136655⟩, True.intro⟩
  decide +kernel

theorem step36121 : Forces 13 101 9 [1,7,6,0,3,0,5,4,0,0,0,2] [] Required := by
  refine advance 6 8 ?_ step76538
  decide +kernel

theorem step16157 : Forces 13 101 8 [1,7,6,0,3,0,5,4,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step36121
  decide +kernel

theorem step16158 : Forces 13 101 8 [1,0,6,7,3,0,5,4,0,0,0,2] [] Required := by
  refine priced 10000 [(411,p 0x65964c4a0524e4c8314318818c3162882),(222,p 0x65964c4a04a4e4c8314318818c3162882),(126,p 0x32cb25a50252722418a18c4162882),(159,p 0x19657292812939120c5162882),(601,p 0xcb2992941118c50e1882),(32,p 0x32ca64a5018c60e1882),(31,p 0xcaa4a5218c60e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step16159 : Forces 13 101 8 [1,0,6,0,3,7,5,4,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step16160 : Forces 13 101 8 [1,0,6,0,3,0,5,4,7,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step16161 : Forces 13 101 8 [1,0,6,0,3,0,5,4,0,7,0,2] [] Required := by
  refine priced 10003 [(385,p 0x64c5a8c98940c49c99262911c83162882),(384,p 0x64c5a8c94940a49c890628d1483162882),(385,p 0x64c5a8a92940949c890628b14830e1882),(1154,p 0x316b0a1082)] ?_
  decide +kernel

theorem step16162 : Forces 13 101 8 [1,0,6,0,3,0,5,4,0,0,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step7427 : Forces 13 101 7 [1,0,6,0,3,0,5,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step16156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16157⟩, True.intro⟩, step16158⟩, True.intro⟩, step16159⟩, True.intro⟩, True.intro⟩, step16160⟩, step16161⟩, step16162⟩, True.intro⟩
  decide +kernel

theorem step7428 : Forces 13 101 7 [1,0,0,6,3,0,5,4,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 9 ?_
  decide +kernel

theorem step7429 : Forces 13 101 7 [1,0,0,0,3,6,5,4,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 9 ?_
  decide +kernel

theorem step7430 : Forces 13 101 7 [1,0,0,0,3,0,5,4,6,0,0,2] [] Required := by
  refine priced 10004 [(109,p 0xcb26292314818a39930c52689a3082),(181,p 0xcb26292314818a39324c51e5962882),(471,p 0x659314918a41320c51e5962882),(181,p 0x659314918a41320c51a5962882),(725,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step16163 : Forces 13 101 8 [1,0,0,0,3,0,5,4,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step136656 : Forces 13 101 11 [1,7,0,0,3,0,5,4,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step136657 : Forces 13 101 11 [1,7,10,0,3,0,5,4,0,6,0,2] [] Required := by
  refine priced 9997 [(161,p 0x3262d464c4a0624e54a31489041862083102),(323,p 0x3262d464c4a0624e54931488e41852082902),(322,p 0x3262d464a4a0524e44831478a41852082902)] ?_
  decide +kernel

theorem step136658 : Forces 13 101 11 [1,7,0,10,3,0,5,4,0,6,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464c4a0624e549314418834518828c2),(689,p 0x3262d45ca4a0524e44831439882c518828c2),(173,p 0xc5ac20c6)] ?_
  decide +kernel

theorem step136659 : Forces 13 101 11 [1,7,0,0,3,10,5,4,0,6,0,2] [] Required := by
  refine priced 9998 [(93,p 0x3262d464c4a0624e312618929544818840c2),(185,p 0x3262d464c4a0624e312618929544718838c2),(92,p 0x3262d464c4a0524e292614929144718838c2),(1297,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step136660 : Forces 13 101 11 [1,7,0,0,3,0,5,4,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step213410 : Forces 13 101 12 [1,7,0,0,3,0,5,4,0,6,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213411 : Forces 13 101 12 [1,7,11,0,3,0,5,4,0,6,10,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step213412 : Forces 13 101 12 [1,7,0,11,3,0,5,4,0,6,10,2] [] Required := by
  refine priced 10003 [(526,p 0x64c4a0524e4c8314418834518828c2),(527,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step213413 : Forces 13 101 12 [1,7,0,0,3,11,5,4,0,6,10,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step213414 : Forces 13 101 12 [1,7,0,0,3,0,5,4,11,6,10,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step136661 : Forces 13 101 11 [1,7,0,0,3,0,5,4,0,6,10,2] [] Required := by
  refine splitGap ?_ step213410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213411⟩, step213412⟩, True.intro⟩, step213413⟩, True.intro⟩, True.intro⟩, step213414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76539 : Forces 13 101 10 [1,7,0,0,3,0,5,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step136656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136657⟩, step136658⟩, True.intro⟩, step136659⟩, True.intro⟩, True.intro⟩, step136660⟩, True.intro⟩, step136661⟩, True.intro⟩
  decide +kernel

theorem step36122 : Forces 13 101 9 [1,7,0,0,3,0,5,4,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step76539
  decide +kernel

theorem step16164 : Forces 13 101 8 [1,7,0,0,3,0,5,4,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step36122
  decide +kernel

theorem step16165 : Forces 13 101 8 [1,0,7,0,3,0,5,4,0,6,0,2] [] Required := by
  refine priced 10003 [(385,p 0x64c5a8c98940c49c99262911c83162882),(384,p 0x64c5a8c94940a49c890628d1483162882),(385,p 0x64c5a8a92940949c890628b14830e1882),(1154,p 0x316b0a1082)] ?_
  decide +kernel

theorem step16166 : Forces 13 101 8 [1,0,0,7,3,0,5,4,0,6,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step16167 : Forces 13 101 8 [1,0,0,0,3,7,5,4,0,6,0,2] [] Required := by
  refine priced 9999 [(86,p 0x64c5a8c98940c49c624c3125268a24082),(29,p 0x64c5a8c98940c49c624c2525268a24082),(86,p 0x64c5a8c98940c49c624c25251e79e3882),(891,p 0x19316a324a5025271a4922082),(431,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step16168 : Forces 13 101 8 [1,0,0,0,3,0,5,4,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41320c51e5962882),(1,p 0x19316a18b4911cc51a4922082),(1,p 0xc98b50f18c51638e1882)] ?_
  decide +kernel

theorem step16169 : Forces 13 101 8 [1,0,0,0,3,0,5,4,0,6,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step7431 : Forces 13 101 7 [1,0,0,0,3,0,5,4,0,6,0,2] [] Required := by
  refine splitGap ?_ step16163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16164⟩, step16165⟩, step16166⟩, True.intro⟩, step16167⟩, True.intro⟩, True.intro⟩, step16168⟩, True.intro⟩, step16169⟩, True.intro⟩
  decide +kernel

theorem step16170 : Forces 13 101 8 [1,0,0,0,3,0,5,4,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step16171 : Forces 13 101 8 [1,7,0,0,3,0,5,4,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16172 : Forces 13 101 8 [1,0,7,0,3,0,5,4,0,0,6,2] [] Required := by
  refine priced 9998 [(238,p 0x32c98940c49c992629120831a3082),(476,p 0x32c98940c49c99262911c83162882),(1429,p 0x294a0a1082),(476,p 0xa1082)] ?_
  decide +kernel

theorem step16173 : Forces 13 101 8 [1,0,0,7,3,0,5,4,0,0,6,2] [] Required := by
  refine priced 10003 [(57,p 0x32c98940c49c99262883106962882),(227,p 0x32c98940b49c89062883106962882),(511,p 0x32c98940949c89062883106962882),(228,p 0x32c98940949c89062873105962882),(57,p 0xc92948d18c50a1082),(170,p 0xa1082)] ?_
  decide +kernel

theorem step16174 : Forces 13 101 8 [1,0,0,0,3,7,5,4,0,0,6,2] [] Required := by
  refine priced 250 [(7,p 0x32c98940c49c624c25252289a3082),(4,p 0x32c98940c49c624c2525227962882),(12,p 0xca64a5025271648e1882),(5,p 0x65325281248e1882),(17,p 0x1725291238a1082),(23,p 0x1238a1082)] ?_
  decide +kernel

theorem step16175 : Forces 13 101 8 [1,0,0,0,3,0,5,4,7,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x326292314818a39324c51e5962882),(166,p 0x326292314818a39324c51e5922082),(334,p 0x20c61248e1882),(333,p 0x1cc61238e1882),(500,p 0x1238a1082)] ?_
  decide +kernel

theorem step16176 : Forces 13 101 8 [1,0,0,0,3,0,5,4,0,7,6,2] [] Required := by
  refine priced 10003 [(702,p 0x19312818939324c5227962882),(87,p 0x12948f1cc51638e1882),(88,p 0x12948f18c51638a1082),(263,p 0x18c61638a1082),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step7432 : Forces 13 101 7 [1,0,0,0,3,0,5,4,0,0,6,2] [] Required := by
  refine splitGap ?_ step16170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16171⟩, step16172⟩, step16173⟩, True.intro⟩, step16174⟩, True.intro⟩, True.intro⟩, step16175⟩, step16176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2948 : Forces 13 101 6 [1,0,0,0,3,0,5,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step7425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7426⟩, step7427⟩, step7428⟩, True.intro⟩, step7429⟩, True.intro⟩, True.intro⟩, step7430⟩, step7431⟩, step7432⟩, True.intro⟩
  decide +kernel

theorem step2949 : Forces 13 101 6 [1,0,0,0,3,0,0,4,5,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x1964c524629055324c51e5962882),(527,p 0x1964c52462904d320c51a5962882),(175,p 0x62d634631438e1882)] ?_
  decide +kernel

theorem step7433 : Forces 13 101 7 [1,0,0,0,3,0,0,4,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a3262504d320c51e5962882),(1,p 0x19316a324a504d11cc51a4922082),(1,p 0x19316a264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step36123 : Forces 13 101 9 [1,6,0,0,3,0,0,4,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step76540 : Forces 13 101 10 [1,6,8,0,3,0,0,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step76541 : Forces 13 101 10 [1,6,8,9,3,0,0,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step136662 : Forces 13 101 11 [1,6,8,0,3,9,0,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step136663 : Forces 13 101 11 [1,6,8,10,3,9,0,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step136664 : Forces 13 101 11 [1,6,8,0,3,9,10,4,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step136665 : Forces 13 101 11 [1,6,8,0,3,9,0,4,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step136666 : Forces 13 101 11 [1,6,8,0,3,9,0,4,0,5,10,2] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step76542 : Forces 13 101 10 [1,6,8,0,3,9,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step136662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136663⟩, True.intro⟩, True.intro⟩, step136664⟩, True.intro⟩, step136665⟩, True.intro⟩, step136666⟩, True.intro⟩
  decide +kernel

theorem step136667 : Forces 13 101 11 [1,6,8,0,3,0,9,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136668 : Forces 13 101 11 [1,6,8,10,3,0,9,4,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step136669 : Forces 13 101 11 [1,6,8,0,3,10,9,4,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step136670 : Forces 13 101 11 [1,6,8,0,3,0,9,4,10,5,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step136671 : Forces 13 101 11 [1,6,8,0,3,0,9,4,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step76543 : Forces 13 101 10 [1,6,8,0,3,0,9,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step136667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136668⟩, True.intro⟩, step136669⟩, True.intro⟩, True.intro⟩, step136670⟩, True.intro⟩, step136671⟩, True.intro⟩
  decide +kernel

theorem step76544 : Forces 13 101 10 [1,6,8,0,3,0,0,4,9,5,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step76545 : Forces 13 101 10 [1,6,8,0,3,0,0,4,0,5,9,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step36124 : Forces 13 101 9 [1,6,8,0,3,0,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step76540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step76541⟩, True.intro⟩, step76542⟩, step76543⟩, True.intro⟩, step76544⟩, True.intro⟩, step76545⟩, True.intro⟩
  decide +kernel

theorem step36125 : Forces 13 101 9 [1,6,0,8,3,0,0,4,0,5,0,2] [] Required := by
  refine priced 10003 [(526,p 0x64c5a8c989415448314418834518828c2),(527,p 0x64c5a8c98941344831439882c518828c2),(526,p 0x316b1e318c)] ?_
  decide +kernel

theorem step76546 : Forces 13 101 10 [1,6,0,0,3,8,0,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step136672 : Forces 13 101 11 [1,6,9,0,3,8,0,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step136673 : Forces 13 101 11 [1,6,9,10,3,8,0,4,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step136674 : Forces 13 101 11 [1,6,9,0,3,8,10,4,0,5,0,2] [] Required := by
  refine priced 2001 [(91,p 0x19316a326250292714930949488e41862083102),(250,p 0x3262d45494a02908),(68,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step136675 : Forces 13 101 11 [1,6,9,0,3,8,0,4,10,5,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step136676 : Forces 13 101 11 [1,6,9,0,3,8,0,4,0,5,10,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step76547 : Forces 13 101 10 [1,6,9,0,3,8,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step136672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136673⟩, True.intro⟩, True.intro⟩, step136674⟩, True.intro⟩, step136675⟩, True.intro⟩, step136676⟩, True.intro⟩
  decide +kernel

theorem step76548 : Forces 13 101 10 [1,6,0,9,3,8,0,4,0,5,0,2] [] Required := by
  refine priced 10000 [(333,p 0x3262d464c4a0a92730839441c834618830c2),(334,p 0x3262d464c4a0992730839439c82c518828c2),(333,p 0x3262d464c4a0990730839439c82c518828c2),(667,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step76549 : Forces 13 101 10 [1,6,0,0,3,8,9,4,0,5,0,2] [] Required := by
  refine priced 9999 [(147,p 0x3262d464c4a05a4e29261492913c718838c2),(147,p 0x3262d464c4a05a4e29261492913c618830c2),(147,p 0x3262d464c4a0524e29261492913c618830c2),(441,p 0x64c5a8a92940d1c318818c2),(442,p 0x64c5a8a92940b1c318818c2),(441,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step76550 : Forces 13 101 10 [1,6,0,0,3,8,0,4,9,5,0,2] [] Required := by
  refine priced 10001 [(588,p 0x3262d4316918b41528e612728f34618830c2),(654,p 0x19316a18b4911ce60e728d1c318818c2),(65,p 0x3262d42d690e738b1c318818c2),(262,p 0x19316a0e73891c318818c2)] ?_
  decide +kernel

theorem step76551 : Forces 13 101 10 [1,6,0,0,3,8,0,4,0,5,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step36126 : Forces 13 101 9 [1,6,0,0,3,8,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step76546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76547⟩, step76548⟩, True.intro⟩, True.intro⟩, step76549⟩, True.intro⟩, step76550⟩, True.intro⟩, step76551⟩, True.intro⟩
  decide +kernel

theorem step76552 : Forces 13 101 10 [1,6,0,0,3,0,8,4,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step136677 : Forces 13 101 11 [1,6,9,0,3,0,8,4,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step136678 : Forces 13 101 11 [1,6,9,10,3,0,8,4,0,5,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d464a4a0524e4483143188),(1,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step136679 : Forces 13 101 11 [1,6,9,0,3,10,8,4,0,5,0,2] [] Required := by
  refine priced 2001 [(91,p 0x19316a326250292714930949488e41862083102),(250,p 0x3262d45494a02908),(68,p 0xc98b5094a42908)] ?_
  decide +kernel

theorem step136680 : Forces 13 101 11 [1,6,9,0,3,0,8,4,10,5,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step136681 : Forces 13 101 11 [1,6,9,0,3,0,8,4,0,5,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step76553 : Forces 13 101 10 [1,6,9,0,3,0,8,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step136677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136678⟩, True.intro⟩, step136679⟩, True.intro⟩, True.intro⟩, step136680⟩, True.intro⟩, step136681⟩, True.intro⟩
  decide +kernel

theorem step76554 : Forces 13 101 10 [1,6,0,9,3,0,8,4,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step76555 : Forces 13 101 10 [1,6,0,0,3,9,8,4,0,5,0,2] [] Required := by
  refine collision 4 6 6 8 12 ?_
  decide +kernel

theorem step76556 : Forces 13 101 10 [1,6,0,0,3,0,8,4,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step136682 : Forces 13 101 11 [1,6,0,0,3,0,8,4,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step136683 : Forces 13 101 11 [1,6,10,0,3,0,8,4,0,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step136684 : Forces 13 101 11 [1,6,0,10,3,0,8,4,0,5,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step136685 : Forces 13 101 11 [1,6,0,0,3,10,8,4,0,5,9,2] [] Required := by
  refine priced 10001 [(1667,p 0xa94940d1c318818c2),(1666,p 0x992940b1c318818c2),(834,p 0x2908)] ?_
  decide +kernel

theorem step136686 : Forces 13 101 11 [1,6,0,0,3,0,8,4,10,5,9,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step76557 : Forces 13 101 10 [1,6,0,0,3,0,8,4,0,5,9,2] [] Required := by
  refine splitGap ?_ step136682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136683⟩, step136684⟩, True.intro⟩, step136685⟩, True.intro⟩, True.intro⟩, step136686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36127 : Forces 13 101 9 [1,6,0,0,3,0,8,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step76552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76553⟩, step76554⟩, True.intro⟩, step76555⟩, True.intro⟩, True.intro⟩, step76556⟩, True.intro⟩, step76557⟩, True.intro⟩
  decide +kernel

theorem step36128 : Forces 13 101 9 [1,6,0,0,3,0,0,4,8,5,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d231682a992628f2c518828c2),(834,p 0x19316a1e68c628b1c318818c2)] ?_
  decide +kernel

theorem step76558 : Forces 13 101 10 [1,6,0,0,3,0,0,4,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step76559 : Forces 13 101 10 [1,6,9,0,3,0,0,4,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step76560 : Forces 13 101 10 [1,6,0,9,3,0,0,4,0,5,8,2] [] Required := by
  refine priced 10 [(1,p 0xc989415448314418834518828c2)] ?_
  decide +kernel

theorem step213415 : Forces 13 101 12 [1,6,0,0,3,9,0,4,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step419367 : Forces 13 101 15 [1,6,11,0,3,9,0,4,0,5,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step419368 : Forces 13 101 15 [1,6,11,14,3,9,0,4,0,5,8,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step419369 : Forces 13 101 15 [1,6,11,0,3,9,14,4,0,5,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step419370 : Forces 13 101 15 [1,6,11,0,3,9,0,4,14,5,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step378891 : Forces 13 101 14 [1,6,11,0,3,9,0,4,0,5,8,2] [] Required := by
  refine splitGap ?_ step419367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419368⟩, True.intro⟩, True.intro⟩, step419369⟩, True.intro⟩, step419370⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306094 : Forces 13 101 13 [1,6,11,0,3,9,0,4,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step378891
  decide +kernel

theorem step213416 : Forces 13 101 12 [1,6,11,0,3,9,0,4,0,5,8,2] [] Required := by
  refine advance 4 6 ?_ step306094
  decide +kernel

theorem step213417 : Forces 13 101 12 [1,6,0,11,3,9,0,4,0,5,8,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step213418 : Forces 13 101 12 [1,6,0,0,3,9,11,4,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step213419 : Forces 13 101 12 [1,6,0,0,3,9,0,4,11,5,8,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step136687 : Forces 13 101 11 [1,6,0,0,3,9,0,4,0,5,8,2] [] Required := by
  refine splitGap ?_ step213415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213416⟩, step213417⟩, True.intro⟩, True.intro⟩, step213418⟩, True.intro⟩, step213419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76561 : Forces 13 101 10 [1,6,0,0,3,9,0,4,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step136687
  decide +kernel

theorem step76562 : Forces 13 101 10 [1,6,0,0,3,0,9,4,0,5,8,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step76563 : Forces 13 101 10 [1,6,0,0,3,0,0,4,9,5,8,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step36129 : Forces 13 101 9 [1,6,0,0,3,0,0,4,0,5,8,2] [] Required := by
  refine splitGap ?_ step76558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76559⟩, step76560⟩, True.intro⟩, step76561⟩, step76562⟩, True.intro⟩, step76563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16177 : Forces 13 101 8 [1,6,0,0,3,0,0,4,0,5,0,2] [] Required := by
  refine splitGap ?_ step36123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36124⟩, step36125⟩, True.intro⟩, step36126⟩, step36127⟩, True.intro⟩, step36128⟩, True.intro⟩, step36129⟩, True.intro⟩
  decide +kernel

theorem step7434 : Forces 13 101 7 [1,6,0,0,3,0,0,4,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step16177
  decide +kernel

end Pure13L101
