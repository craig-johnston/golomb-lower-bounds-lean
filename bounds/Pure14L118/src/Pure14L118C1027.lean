import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42905 : Forces 14 118 11 [3,1,0,9,0,0,8,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step42906 : Forces 14 118 11 [3,1,10,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step42907 : Forces 14 118 11 [3,1,0,9,10,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(732,p 0x6db35492a520e4c831439882c518828c2),(244,p 0x6db35492a4a0e4c831439882c518828c2),(244,p 0x36a94a49325071e318a24418818c2),(487,p 0x16b588420318c)] ?_
  decide +kernel

theorem step81995 : Forces 14 118 12 [3,1,0,9,0,10,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step81996 : Forces 14 118 12 [3,1,11,9,0,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(580,p 0x36d9aa49529071283111ca40c51862882942),(434,p 0x6d72949264a0e21061a2948),(435,p 0xdae52924c841c314a),(435,p 0xdaa52924c841c314a)] ?_
  decide +kernel

theorem step81997 : Forces 14 118 12 [3,1,0,9,11,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128309414420834618828c2),(1,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step130273 : Forces 14 118 13 [3,1,0,9,0,10,8,11,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130274 : Forces 14 118 13 [3,1,12,9,0,10,8,11,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step159302 : Forces 14 118 14 [3,1,0,9,12,10,8,11,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step159303 : Forces 14 118 14 [3,1,13,9,12,10,8,11,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step159304 : Forces 14 118 14 [3,1,0,9,12,10,8,11,6,13,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step159305 : Forces 14 118 14 [3,1,0,9,12,10,8,11,6,0,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step130275 : Forces 14 118 13 [3,1,0,9,12,10,8,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step159302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159304⟩, step159305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130276 : Forces 14 118 13 [3,1,0,9,0,10,8,11,6,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step130277 : Forces 14 118 13 [3,1,0,9,0,10,8,11,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step81998 : Forces 14 118 12 [3,1,0,9,0,10,8,11,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130274⟩, True.intro⟩, step130275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130276⟩, step130277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81999 : Forces 14 118 12 [3,1,0,9,0,10,8,0,6,11,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad435692e520e250622394834518828c2),(527,p 0x366ad435692a520e25061e31482c518828c2)] ?_
  decide +kernel

theorem step82000 : Forces 14 118 12 [3,1,0,9,0,10,8,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step42908 : Forces 14 118 11 [3,1,0,9,0,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step81995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81996⟩, True.intro⟩, step81997⟩, True.intro⟩, True.intro⟩, step81998⟩, True.intro⟩, step81999⟩, step82000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82001 : Forces 14 118 12 [3,1,0,9,0,0,8,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step82002 : Forces 14 118 12 [3,1,11,9,0,0,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step82003 : Forces 14 118 12 [3,1,0,9,11,0,8,10,6,0,0,5,2] [] Required := by
  refine priced 10004 [(938,p 0x36d9aa48a520528e4c831439882c518828c2),(312,p 0x6d529491e318a24418818c2),(625,p 0xb5ac318c)] ?_
  decide +kernel

theorem step130278 : Forces 14 118 13 [3,1,0,9,0,11,8,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130279 : Forces 14 118 13 [3,1,12,9,0,11,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step159306 : Forces 14 118 14 [3,1,0,9,12,11,8,10,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step159307 : Forces 14 118 14 [3,1,13,9,12,11,8,10,6,0,0,5,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step159308 : Forces 14 118 14 [3,1,0,9,12,11,8,10,6,13,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step159309 : Forces 14 118 14 [3,1,0,9,12,11,8,10,6,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step130280 : Forces 14 118 13 [3,1,0,9,12,11,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step159306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159308⟩, step159309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130281 : Forces 14 118 13 [3,1,0,9,0,11,8,10,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step130282 : Forces 14 118 13 [3,1,0,9,0,11,8,10,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82004 : Forces 14 118 12 [3,1,0,9,0,11,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130279⟩, True.intro⟩, step130280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130281⟩, step130282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82005 : Forces 14 118 12 [3,1,0,9,0,0,8,10,6,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x1b356a1ab48b5a09a239482c518828c2),(1,p 0xd9ab50b5a499e31482c518820c2)] ?_
  decide +kernel

theorem step82006 : Forces 14 118 12 [3,1,0,9,0,0,8,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step42909 : Forces 14 118 11 [3,1,0,9,0,0,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step82001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82002⟩, True.intro⟩, step82003⟩, step82004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82005⟩, step82006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42910 : Forces 14 118 11 [3,1,0,9,0,0,8,0,6,10,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0x6cd5a86ad25ca41c9a2394834518828c2),(172,p 0x6cd5a86ad254a41c99e31482c518820c2)] ?_
  decide +kernel

theorem step82007 : Forces 14 118 12 [3,1,0,9,0,0,8,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step82008 : Forces 14 118 12 [3,1,11,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step130283 : Forces 14 118 13 [3,1,0,9,11,0,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130284 : Forces 14 118 13 [3,1,12,9,11,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step130285 : Forces 14 118 13 [3,1,0,9,11,12,8,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step130286 : Forces 14 118 13 [3,1,0,9,11,0,8,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step130287 : Forces 14 118 13 [3,1,0,9,11,0,8,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step82009 : Forces 14 118 12 [3,1,0,9,11,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step130283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130284⟩, True.intro⟩, True.intro⟩, step130285⟩, True.intro⟩, step130286⟩, True.intro⟩, step130287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130288 : Forces 14 118 13 [3,1,0,9,0,11,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130289 : Forces 14 118 13 [3,1,12,9,0,11,8,0,6,0,10,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a49321071a2948)] ?_
  decide +kernel

theorem step159310 : Forces 14 118 14 [3,1,0,9,12,11,8,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159311 : Forces 14 118 14 [3,1,13,9,12,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step159312 : Forces 14 118 14 [3,1,0,9,12,11,8,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step159313 : Forces 14 118 14 [3,1,0,9,12,11,8,0,6,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step130290 : Forces 14 118 13 [3,1,0,9,12,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step159310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159312⟩, True.intro⟩, step159313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159314 : Forces 14 118 14 [3,1,0,9,0,11,8,12,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159315 : Forces 14 118 14 [3,1,13,9,0,11,8,12,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step172972 : Forces 14 118 15 [3,1,0,9,13,11,8,12,6,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step172973 : Forces 14 118 15 [3,1,14,9,13,11,8,12,6,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step172974 : Forces 14 118 15 [3,1,0,9,13,11,8,12,6,14,10,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step159316 : Forces 14 118 14 [3,1,0,9,13,11,8,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step172972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159317 : Forces 14 118 14 [3,1,0,9,0,11,8,12,6,13,10,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step130291 : Forces 14 118 13 [3,1,0,9,0,11,8,12,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step159314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159315⟩, True.intro⟩, step159316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130292 : Forces 14 118 13 [3,1,0,9,0,11,8,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82010 : Forces 14 118 12 [3,1,0,9,0,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step130288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130289⟩, True.intro⟩, step130290⟩, True.intro⟩, True.intro⟩, step130291⟩, True.intro⟩, step130292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82011 : Forces 14 118 12 [3,1,0,9,0,0,8,11,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step82012 : Forces 14 118 12 [3,1,0,9,0,0,8,0,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step42911 : Forces 14 118 11 [3,1,0,9,0,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step82007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82008⟩, True.intro⟩, step82009⟩, step82010⟩, True.intro⟩, step82011⟩, True.intro⟩, step82012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22633 : Forces 14 118 10 [3,1,0,9,0,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42906⟩, True.intro⟩, step42907⟩, step42908⟩, True.intro⟩, step42909⟩, True.intro⟩, step42910⟩, step42911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42912 : Forces 14 118 11 [3,1,0,0,9,0,8,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step130293 : Forces 14 118 13 [3,1,10,0,9,0,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step130294 : Forces 14 118 13 [3,1,10,12,9,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step159318 : Forces 14 118 14 [3,1,10,0,9,12,8,0,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step159319 : Forces 14 118 14 [3,1,10,13,9,12,8,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step159320 : Forces 14 118 14 [3,1,10,0,9,12,8,13,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step159321 : Forces 14 118 14 [3,1,10,0,9,12,8,0,6,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290712830841468a41852082902)] ?_
  decide +kernel

theorem step159322 : Forces 14 118 14 [3,1,10,0,9,12,8,0,6,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step130295 : Forces 14 118 13 [3,1,10,0,9,12,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step159318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159320⟩, True.intro⟩, step159321⟩, step159322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130296 : Forces 14 118 13 [3,1,10,0,9,0,8,12,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x36d9aa48a520528e4c831468a41852082902),(556,p 0x6d529491e318a2c420c2104),(278,p 0xdaa52923c63142108)] ?_
  decide +kernel

theorem step130297 : Forces 14 118 13 [3,1,10,0,9,0,8,0,6,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831468a41852082902)] ?_
  decide +kernel

theorem step130298 : Forces 14 118 13 [3,1,10,0,9,0,8,0,6,0,12,5,2] [] Required := by
  refine priced 10000 [(769,p 0x1b35492a4a0e4c731468a41852082902),(513,p 0xa94a49321071e318a2c420c2104),(1026,p 0x15294926420e3c63142108)] ?_
  decide +kernel

theorem step82013 : Forces 14 118 12 [3,1,10,0,9,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130294⟩, True.intro⟩, step130295⟩, True.intro⟩, step130296⟩, True.intro⟩, step130297⟩, step130298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42913 : Forces 14 118 11 [3,1,10,0,9,0,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step82013
  decide +kernel

theorem step42914 : Forces 14 118 11 [3,1,0,10,9,0,8,0,6,0,0,5,2] [] Required := by
  refine priced 10004 [(732,p 0x6db35492a520e4c831439882c518828c2),(244,p 0x6db35492a4a0e4c831439882c518828c2),(244,p 0x36a94a49325071e318a24418818c2),(487,p 0x16b588420318c)] ?_
  decide +kernel

theorem step82014 : Forces 14 118 12 [3,1,0,0,9,10,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step159323 : Forces 14 118 14 [3,1,11,0,9,10,8,0,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step159324 : Forces 14 118 14 [3,1,11,13,9,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step159325 : Forces 14 118 14 [3,1,11,0,9,10,8,13,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step159326 : Forces 14 118 14 [3,1,11,0,9,10,8,0,6,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step159327 : Forces 14 118 14 [3,1,11,0,9,10,8,0,6,0,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step130299 : Forces 14 118 13 [3,1,11,0,9,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step159323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159325⟩, True.intro⟩, step159326⟩, step159327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82015 : Forces 14 118 12 [3,1,11,0,9,10,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step130299
  decide +kernel

theorem step82016 : Forces 14 118 12 [3,1,0,11,9,10,8,0,6,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128309414420834618828c2),(1,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step82017 : Forces 14 118 12 [3,1,0,0,9,10,8,11,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step82018 : Forces 14 118 12 [3,1,0,0,9,10,8,0,6,11,0,5,2] [] Required := by
  refine priced 9997 [(690,p 0x366ad435692a520e250610828f2c518828c2),(344,p 0x366ad435692a520e250610828d2c518820c2),(345,p 0x316b1284091c318818c2)] ?_
  decide +kernel

theorem step82019 : Forces 14 118 12 [3,1,0,0,9,10,8,0,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step42915 : Forces 14 118 11 [3,1,0,0,9,10,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step82014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82015⟩, step82016⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82017⟩, True.intro⟩, step82018⟩, step82019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42916 : Forces 14 118 11 [3,1,0,0,9,0,8,10,6,0,0,5,2] [] Required := by
  refine priced 9999 [(769,p 0x6db354916a40a51c992628f2c518828c2),(257,p 0x1b54a52478c628b24418820c2),(512,p 0x1b54a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step42917 : Forces 14 118 11 [3,1,0,0,9,0,8,0,6,10,0,5,2] [] Required := by
  refine priced 9999 [(106,p 0x6cd5a86ad25ca41c992628f2c518828c2),(639,p 0x6cd5a86ad254a41c990628f2c518828c2),(212,p 0x6cd5a86ad254a41c990628d2c518828c2),(320,p 0x365ad44c841c78e628b1c318818c2),(212,p 0x421018c60e18c4)] ?_
  decide +kernel

theorem step82020 : Forces 14 118 12 [3,1,0,0,9,0,8,0,6,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step82021 : Forces 14 118 12 [3,1,11,0,9,0,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step130300 : Forces 14 118 13 [3,1,0,11,9,0,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130301 : Forces 14 118 13 [3,1,12,11,9,0,8,0,6,0,10,5,2] [] Required := by
  refine priced 10000 [(769,p 0x1b35492a4a0e4c73143188),(1539,p 0xa94a49321071e318a)] ?_
  decide +kernel

theorem step130302 : Forces 14 118 13 [3,1,0,11,9,12,8,0,6,0,10,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step130303 : Forces 14 118 13 [3,1,0,11,9,0,8,12,6,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step130304 : Forces 14 118 13 [3,1,0,11,9,0,8,0,6,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step82022 : Forces 14 118 12 [3,1,0,11,9,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step130300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130301⟩, True.intro⟩, True.intro⟩, step130302⟩, True.intro⟩, step130303⟩, True.intro⟩, step130304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130305 : Forces 14 118 13 [3,1,0,0,9,11,8,0,6,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130306 : Forces 14 118 13 [3,1,12,0,9,11,8,0,6,0,10,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step159328 : Forces 14 118 14 [3,1,0,12,9,11,8,0,6,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159329 : Forces 14 118 14 [3,1,13,12,9,11,8,0,6,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step159330 : Forces 14 118 14 [3,1,0,12,9,11,8,13,6,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step159331 : Forces 14 118 14 [3,1,0,12,9,11,8,0,6,13,10,5,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step130307 : Forces 14 118 13 [3,1,0,12,9,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step159328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159330⟩, True.intro⟩, step159331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130308 : Forces 14 118 13 [3,1,0,0,9,11,8,12,6,0,10,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step130309 : Forces 14 118 13 [3,1,0,0,9,11,8,0,6,12,10,5,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step82023 : Forces 14 118 12 [3,1,0,0,9,11,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step130305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130306⟩, step130307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130308⟩, True.intro⟩, step130309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82024 : Forces 14 118 12 [3,1,0,0,9,0,8,11,6,0,10,5,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step82025 : Forces 14 118 12 [3,1,0,0,9,0,8,0,6,11,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step42918 : Forces 14 118 11 [3,1,0,0,9,0,8,0,6,0,10,5,2] [] Required := by
  refine splitGap ?_ step82020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82021⟩, step82022⟩, True.intro⟩, step82023⟩, True.intro⟩, step82024⟩, True.intro⟩, step82025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22634 : Forces 14 118 10 [3,1,0,0,9,0,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42913⟩, step42914⟩, True.intro⟩, step42915⟩, True.intro⟩, step42916⟩, True.intro⟩, step42917⟩, step42918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42919 : Forces 14 118 11 [3,1,0,0,0,9,8,0,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step42920 : Forces 14 118 11 [3,1,10,0,0,9,8,0,6,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step82026 : Forces 14 118 12 [3,1,0,10,0,9,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82027 : Forces 14 118 12 [3,1,11,10,0,9,8,0,6,0,0,5,2] [] Required := by
  refine priced 10002 [(580,p 0x36d9aa49529071283111ca40c51862882942),(434,p 0x6d72949264a0e21061a2948),(435,p 0xdae52924c841c314a),(435,p 0xdaa52924c841c314a)] ?_
  decide +kernel

theorem step130310 : Forces 14 118 13 [3,1,0,10,11,9,8,0,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step130311 : Forces 14 118 13 [3,1,12,10,11,9,8,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step130312 : Forces 14 118 13 [3,1,0,10,11,9,8,12,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step130313 : Forces 14 118 13 [3,1,0,10,11,9,8,0,6,12,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step130314 : Forces 14 118 13 [3,1,0,10,11,9,8,0,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step82028 : Forces 14 118 12 [3,1,0,10,11,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130312⟩, True.intro⟩, step130313⟩, step130314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82029 : Forces 14 118 12 [3,1,0,10,0,9,8,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step82030 : Forces 14 118 12 [3,1,0,10,0,9,8,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step130315 : Forces 14 118 13 [3,1,0,10,0,9,8,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130316 : Forces 14 118 13 [3,1,12,10,0,9,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step159332 : Forces 14 118 14 [3,1,0,10,12,9,8,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159333 : Forces 14 118 14 [3,1,13,10,12,9,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step159334 : Forces 14 118 14 [3,1,0,10,12,9,8,13,6,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step159335 : Forces 14 118 14 [3,1,0,10,12,9,8,0,6,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step130317 : Forces 14 118 13 [3,1,0,10,12,9,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step159332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159334⟩, True.intro⟩, step159335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130318 : Forces 14 118 13 [3,1,0,10,0,9,8,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step130319 : Forces 14 118 13 [3,1,0,10,0,9,8,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step82031 : Forces 14 118 12 [3,1,0,10,0,9,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step130315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130316⟩, True.intro⟩, step130317⟩, True.intro⟩, True.intro⟩, step130318⟩, True.intro⟩, step130319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42921 : Forces 14 118 11 [3,1,0,10,0,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step82026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82027⟩, True.intro⟩, step82028⟩, True.intro⟩, True.intro⟩, step82029⟩, True.intro⟩, step82030⟩, step82031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82032 : Forces 14 118 12 [3,1,0,0,10,9,8,0,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step159336 : Forces 14 118 14 [3,1,11,0,10,9,8,0,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step159337 : Forces 14 118 14 [3,1,11,13,10,9,8,0,6,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step159338 : Forces 14 118 14 [3,1,11,0,10,9,8,13,6,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step159339 : Forces 14 118 14 [3,1,11,0,10,9,8,0,6,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step159340 : Forces 14 118 14 [3,1,11,0,10,9,8,0,6,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step130320 : Forces 14 118 13 [3,1,11,0,10,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step159336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159338⟩, True.intro⟩, step159339⟩, step159340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82033 : Forces 14 118 12 [3,1,11,0,10,9,8,0,6,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step130320
  decide +kernel

theorem step82034 : Forces 14 118 12 [3,1,0,11,10,9,8,0,6,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4972907128309414420834618828c2),(1,p 0x1b6cd524a928389418420a2c518828c2)] ?_
  decide +kernel

theorem step82035 : Forces 14 118 12 [3,1,0,0,10,9,8,11,6,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step82036 : Forces 14 118 12 [3,1,0,0,10,9,8,0,6,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step130321 : Forces 14 118 13 [3,1,0,0,10,9,8,0,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130322 : Forces 14 118 13 [3,1,12,0,10,9,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step159341 : Forces 14 118 14 [3,1,0,12,10,9,8,0,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159342 : Forces 14 118 14 [3,1,13,12,10,9,8,0,6,0,11,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step159343 : Forces 14 118 14 [3,1,0,12,10,9,8,13,6,0,11,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step159344 : Forces 14 118 14 [3,1,0,12,10,9,8,0,6,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step130323 : Forces 14 118 13 [3,1,0,12,10,9,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step159341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159343⟩, True.intro⟩, step159344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130324 : Forces 14 118 13 [3,1,0,0,10,9,8,12,6,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step130325 : Forces 14 118 13 [3,1,0,0,10,9,8,0,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step82037 : Forces 14 118 12 [3,1,0,0,10,9,8,0,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step130321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130322⟩, step130323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130324⟩, True.intro⟩, step130325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42922 : Forces 14 118 11 [3,1,0,0,10,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step82032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82033⟩, step82034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82035⟩, True.intro⟩, step82036⟩, step82037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82038 : Forces 14 118 12 [3,1,0,0,0,9,8,10,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step82039 : Forces 14 118 12 [3,1,11,0,0,9,8,10,6,0,0,5,2] [] Required := by
  refine priced 10002 [(152,p 0x1b6cb524529029471e58841842082102),(1515,p 0xdae529229481e58841842082102),(606,p 0x6d529491a2108),(454,p 0x5d529491a2108),(606,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step130326 : Forces 14 118 13 [3,1,0,11,0,9,8,10,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130327 : Forces 14 118 13 [3,1,12,11,0,9,8,10,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step159345 : Forces 14 118 14 [3,1,0,11,12,9,8,10,6,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step159346 : Forces 14 118 14 [3,1,13,11,12,9,8,10,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step159347 : Forces 14 118 14 [3,1,0,11,12,9,8,10,6,13,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step159348 : Forces 14 118 14 [3,1,0,11,12,9,8,10,6,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step130328 : Forces 14 118 13 [3,1,0,11,12,9,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step159345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159347⟩, step159348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130329 : Forces 14 118 13 [3,1,0,11,0,9,8,10,6,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step130330 : Forces 14 118 13 [3,1,0,11,0,9,8,10,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step82040 : Forces 14 118 12 [3,1,0,11,0,9,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130327⟩, True.intro⟩, step130328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130329⟩, step130330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82041 : Forces 14 118 12 [3,1,0,0,11,9,8,10,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0xdb66a92294814a38f2c518828c2),(834,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step82042 : Forces 14 118 12 [3,1,0,0,0,9,8,10,6,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step82043 : Forces 14 118 12 [3,1,0,0,0,9,8,10,6,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step42923 : Forces 14 118 11 [3,1,0,0,0,9,8,10,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step82038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82039⟩, step82040⟩, step82041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82042⟩, step82043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42924 : Forces 14 118 11 [3,1,0,0,0,9,8,0,6,10,0,5,2] [] Required := by
  refine priced 9999 [(147,p 0x6cd5a86ad25ca41c520c4cf34618828c2),(441,p 0x6cd5a86ad254a41c4a0c44f2c518828c2),(441,p 0x6cd5a86ad254a41c4a0c3cd2c518820c2),(147,p 0x356b26420e3491c318818c2),(148,p 0xb5ac4a103491c318818c2)] ?_
  decide +kernel

theorem step42925 : Forces 14 118 11 [3,1,0,0,0,9,8,0,6,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step22635 : Forces 14 118 10 [3,1,0,0,0,9,8,0,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42920⟩, step42921⟩, step42922⟩, True.intro⟩, True.intro⟩, step42923⟩, True.intro⟩, step42924⟩, step42925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42926 : Forces 14 118 11 [3,1,0,0,0,0,8,9,6,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step42927 : Forces 14 118 11 [3,1,10,0,0,0,8,9,6,0,0,5,2] [] Required := by
  refine priced 10000 [(1176,p 0x36b94a48a52089e58841842082102),(589,p 0xdae52923cb2c420c2104),(588,p 0x1b54a5247962108),(588,p 0x1754a5247962108),(588,p 0x1754a5246962108)] ?_
  decide +kernel

theorem step82044 : Forces 14 118 12 [3,1,0,10,0,0,8,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step82045 : Forces 14 118 12 [3,1,11,10,0,0,8,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step82046 : Forces 14 118 12 [3,1,0,10,11,0,8,9,6,0,0,5,2] [] Required := by
  refine priced 9999 [(816,p 0x36d9aa48b520528e4c931439882c518828c2),(408,p 0x6d529491e318a24418818c2),(205,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step130331 : Forces 14 118 13 [3,1,0,10,0,11,8,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130332 : Forces 14 118 13 [3,1,12,10,0,11,8,9,6,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step130333 : Forces 14 118 13 [3,1,0,10,12,11,8,9,6,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step130334 : Forces 14 118 13 [3,1,0,10,0,11,8,9,6,12,0,5,2] [] Required := by
  refine priced 10001 [(556,p 0x6cd5a86ad22d6822394834518828c2),(555,p 0x366ad431691e31482c518820c2)] ?_
  decide +kernel

theorem step130335 : Forces 14 118 13 [3,1,0,10,0,11,8,9,6,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step82047 : Forces 14 118 12 [3,1,0,10,0,11,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130332⟩, True.intro⟩, step130333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130334⟩, step130335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82048 : Forces 14 118 12 [3,1,0,10,0,0,8,9,6,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step130336 : Forces 14 118 13 [3,1,0,10,0,0,8,9,6,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step130337 : Forces 14 118 13 [3,1,12,10,0,0,8,9,6,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step130338 : Forces 14 118 13 [3,1,0,10,12,0,8,9,6,0,11,5,2] [] Required := by
  refine priced 10003 [(667,p 0xd9aa48b520528e4c831439882c518828c2),(1333,p 0x1529491e318a1c318818c2)] ?_
  decide +kernel

theorem step159349 : Forces 14 118 14 [3,1,0,10,0,12,8,9,6,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159350 : Forces 14 118 14 [3,1,13,10,0,12,8,9,6,0,11,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step159351 : Forces 14 118 14 [3,1,0,10,13,12,8,9,6,0,11,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step159352 : Forces 14 118 14 [3,1,0,10,0,12,8,9,6,13,11,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step130339 : Forces 14 118 13 [3,1,0,10,0,12,8,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step159349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159350⟩, True.intro⟩, step159351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130340 : Forces 14 118 13 [3,1,0,10,0,0,8,9,6,12,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step82049 : Forces 14 118 12 [3,1,0,10,0,0,8,9,6,0,11,5,2] [] Required := by
  refine splitGap ?_ step130336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130337⟩, True.intro⟩, step130338⟩, step130339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42928 : Forces 14 118 11 [3,1,0,10,0,0,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step82044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82045⟩, True.intro⟩, step82046⟩, step82047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82048⟩, step82049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42929 : Forces 14 118 11 [3,1,0,0,10,0,8,9,6,0,0,5,2] [] Required := by
  refine priced 9999 [(769,p 0x6db354916a40a51c992628f2c518828c2),(257,p 0x1b54a52478c628b24418820c2),(512,p 0x1b54a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step82050 : Forces 14 118 12 [3,1,0,0,0,10,8,9,6,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step82051 : Forces 14 118 12 [3,1,11,0,0,10,8,9,6,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step130341 : Forces 14 118 13 [3,1,0,11,0,10,8,9,6,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step130342 : Forces 14 118 13 [3,1,12,11,0,10,8,9,6,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step130343 : Forces 14 118 13 [3,1,0,11,12,10,8,9,6,0,0,5,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step130344 : Forces 14 118 13 [3,1,0,11,0,10,8,9,6,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step130345 : Forces 14 118 13 [3,1,0,11,0,10,8,9,6,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step82052 : Forces 14 118 12 [3,1,0,11,0,10,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step130341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130342⟩, True.intro⟩, step130343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130344⟩, step130345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82053 : Forces 14 118 12 [3,1,0,0,11,10,8,9,6,0,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0xdb66a92294814a38f2c518828c2),(834,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step82054 : Forces 14 118 12 [3,1,0,0,0,10,8,9,6,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step82055 : Forces 14 118 12 [3,1,0,0,0,10,8,9,6,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step42930 : Forces 14 118 11 [3,1,0,0,0,10,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step82050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82051⟩, step82052⟩, step82053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step82054⟩, step82055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42931 : Forces 14 118 11 [3,1,0,0,0,0,8,9,6,10,0,5,2] [] Required := by
  refine priced 10000 [(167,p 0x366ad4356916b4154cf2c518828c2),(833,p 0x366ad4356916b41544d2c518828c2),(333,p 0xf2c91c318818c2)] ?_
  decide +kernel

theorem step42932 : Forces 14 118 11 [3,1,0,0,0,0,8,9,6,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step22636 : Forces 14 118 10 [3,1,0,0,0,0,8,9,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step42926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42927⟩, step42928⟩, step42929⟩, step42930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42931⟩, step42932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22637 : Forces 14 118 10 [3,1,0,0,0,0,8,0,6,9,0,5,2] [] Required := by
  refine priced 10002 [(175,p 0xd9ab50d5a4b94839544f2c518828c2),(702,p 0xd9ab50d5a4a94839344f2c518828c2),(176,p 0xd9ab50b5a4a9283913cb24418820c2),(175,p 0xd5ac990838f3491c318818c2),(176,p 0x2d6b10840f2c91c318818c2)] ?_
  decide +kernel

end Pure14L118
