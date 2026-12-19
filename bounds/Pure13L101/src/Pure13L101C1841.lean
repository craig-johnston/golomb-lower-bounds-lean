import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45508 : Forces 13 101 9 [2,1,0,0,0,0,6,0,7,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step45509 : Forces 13 101 9 [2,1,8,0,0,0,6,0,7,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step157087 : Forces 13 101 11 [2,1,0,8,0,0,6,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step157088 : Forces 13 101 11 [2,1,10,8,0,0,6,0,7,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step239470 : Forces 13 101 12 [2,1,0,8,10,0,6,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step239471 : Forces 13 101 12 [2,1,11,8,10,0,6,0,7,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step334916 : Forces 13 101 13 [2,1,0,8,10,11,6,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334917 : Forces 13 101 13 [2,1,12,8,10,11,6,0,7,0,5,4] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step334918 : Forces 13 101 13 [2,1,0,8,10,11,6,12,7,0,5,4] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step334919 : Forces 13 101 13 [2,1,0,8,10,11,6,0,7,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step239472 : Forces 13 101 12 [2,1,0,8,10,11,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334918⟩, True.intro⟩, step334919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239473 : Forces 13 101 12 [2,1,0,8,10,0,6,11,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step239474 : Forces 13 101 12 [2,1,0,8,10,0,6,0,7,11,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step157089 : Forces 13 101 11 [2,1,0,8,10,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step239470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239471⟩, True.intro⟩, True.intro⟩, step239472⟩, True.intro⟩, step239473⟩, True.intro⟩, step239474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239475 : Forces 13 101 12 [2,1,0,8,0,10,6,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step239476 : Forces 13 101 12 [2,1,11,8,0,10,6,0,7,0,5,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step334920 : Forces 13 101 13 [2,1,0,8,11,10,6,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334921 : Forces 13 101 13 [2,1,12,8,11,10,6,0,7,0,5,4] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step334922 : Forces 13 101 13 [2,1,0,8,11,10,6,12,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step334923 : Forces 13 101 13 [2,1,0,8,11,10,6,0,7,12,5,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step239477 : Forces 13 101 12 [2,1,0,8,11,10,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334922⟩, True.intro⟩, step334923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334924 : Forces 13 101 13 [2,1,0,8,0,10,6,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334925 : Forces 13 101 13 [2,1,12,8,0,10,6,11,7,0,5,4] [] Required := by
  refine priced 9 [(1,p 0x192d491e3148),(1,p 0x1929491a3148)] ?_
  decide +kernel

theorem step396745 : Forces 13 101 14 [2,1,0,8,12,10,6,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396746 : Forces 13 101 14 [2,1,13,8,12,10,6,11,7,0,5,4] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step396747 : Forces 13 101 14 [2,1,0,8,12,10,6,11,7,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step334926 : Forces 13 101 13 [2,1,0,8,12,10,6,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step396745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334927 : Forces 13 101 13 [2,1,0,8,0,10,6,11,7,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step239478 : Forces 13 101 12 [2,1,0,8,0,10,6,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step334924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334925⟩, True.intro⟩, step334926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239479 : Forces 13 101 12 [2,1,0,8,0,10,6,0,7,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step157090 : Forces 13 101 11 [2,1,0,8,0,10,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step239475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239476⟩, True.intro⟩, step239477⟩, True.intro⟩, True.intro⟩, step239478⟩, True.intro⟩, step239479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239480 : Forces 13 101 12 [2,1,0,8,0,0,6,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step239481 : Forces 13 101 12 [2,1,11,8,0,0,6,10,7,0,5,4] [] Required := by
  refine priced 3 [(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step334928 : Forces 13 101 13 [2,1,0,8,11,0,6,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step334929 : Forces 13 101 13 [2,1,12,8,11,0,6,10,7,0,5,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step334930 : Forces 13 101 13 [2,1,0,8,11,12,6,10,7,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step334931 : Forces 13 101 13 [2,1,0,8,11,0,6,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239482 : Forces 13 101 12 [2,1,0,8,11,0,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step334928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334929⟩, True.intro⟩, True.intro⟩, step334930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239483 : Forces 13 101 12 [2,1,0,8,0,11,6,10,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step239484 : Forces 13 101 12 [2,1,0,8,0,0,6,10,7,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157091 : Forces 13 101 11 [2,1,0,8,0,0,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step239480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239481⟩, True.intro⟩, step239482⟩, step239483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157092 : Forces 13 101 11 [2,1,0,8,0,0,6,0,7,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step93697 : Forces 13 101 10 [2,1,0,8,0,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step157087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157088⟩, True.intro⟩, step157089⟩, step157090⟩, True.intro⟩, step157091⟩, True.intro⟩, step157092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45510 : Forces 13 101 9 [2,1,0,8,0,0,6,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93697
  decide +kernel

theorem step157093 : Forces 13 101 11 [2,1,0,0,8,0,6,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step334932 : Forces 13 101 13 [2,1,10,0,8,0,6,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step334933 : Forces 13 101 13 [2,1,10,12,8,0,6,0,7,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step429391 : Forces 13 101 15 [2,1,10,0,8,12,6,0,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step429392 : Forces 13 101 15 [2,1,10,14,8,12,6,0,7,0,5,4] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step429393 : Forces 13 101 15 [2,1,10,0,8,12,6,14,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step429394 : Forces 13 101 15 [2,1,10,0,8,12,6,0,7,14,5,4] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step396748 : Forces 13 101 14 [2,1,10,0,8,12,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step429391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429393⟩, True.intro⟩, step429394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334934 : Forces 13 101 13 [2,1,10,0,8,12,6,0,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step396748
  decide +kernel

theorem step429395 : Forces 13 101 15 [2,1,10,0,8,0,6,12,7,0,5,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step429396 : Forces 13 101 15 [2,1,10,14,8,0,6,12,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step443353 : Forces 13 101 16 [2,1,10,0,8,14,6,12,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443354 : Forces 13 101 16 [2,1,10,15,8,14,6,12,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step443355 : Forces 13 101 16 [2,1,10,0,8,14,6,12,7,15,5,4] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step429397 : Forces 13 101 15 [2,1,10,0,8,14,6,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step443353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429398 : Forces 13 101 15 [2,1,10,0,8,0,6,12,7,14,5,4] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step396749 : Forces 13 101 14 [2,1,10,0,8,0,6,12,7,0,5,4] [] Required := by
  refine splitGap ?_ step429395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429396⟩, True.intro⟩, step429397⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334935 : Forces 13 101 13 [2,1,10,0,8,0,6,12,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step396749
  decide +kernel

theorem step334936 : Forces 13 101 13 [2,1,10,0,8,0,6,0,7,12,5,4] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step239485 : Forces 13 101 12 [2,1,10,0,8,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step334933⟩, True.intro⟩, step334934⟩, True.intro⟩, step334935⟩, True.intro⟩, step334936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157094 : Forces 13 101 11 [2,1,10,0,8,0,6,0,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step239485
  decide +kernel

theorem step239486 : Forces 13 101 12 [2,1,0,10,8,0,6,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step239487 : Forces 13 101 12 [2,1,11,10,8,0,6,0,7,0,5,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step334937 : Forces 13 101 13 [2,1,0,10,8,11,6,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334938 : Forces 13 101 13 [2,1,12,10,8,11,6,0,7,0,5,4] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step334939 : Forces 13 101 13 [2,1,0,10,8,11,6,12,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step334940 : Forces 13 101 13 [2,1,0,10,8,11,6,0,7,12,5,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step239488 : Forces 13 101 12 [2,1,0,10,8,11,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334939⟩, True.intro⟩, step334940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239489 : Forces 13 101 12 [2,1,0,10,8,0,6,11,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step239490 : Forces 13 101 12 [2,1,0,10,8,0,6,0,7,11,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step157095 : Forces 13 101 11 [2,1,0,10,8,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step239486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239487⟩, True.intro⟩, True.intro⟩, step239488⟩, True.intro⟩, step239489⟩, True.intro⟩, step239490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239491 : Forces 13 101 12 [2,1,0,0,8,10,6,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step396750 : Forces 13 101 14 [2,1,11,0,8,10,6,0,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step396751 : Forces 13 101 14 [2,1,11,13,8,10,6,0,7,0,5,4] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step443356 : Forces 13 101 16 [2,1,11,0,8,10,6,13,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443357 : Forces 13 101 16 [2,1,11,15,8,10,6,13,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step443358 : Forces 13 101 16 [2,1,11,0,8,10,6,13,7,15,5,4] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step429399 : Forces 13 101 15 [2,1,11,0,8,10,6,13,7,0,5,4] [] Required := by
  refine splitGap ?_ step443356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396752 : Forces 13 101 14 [2,1,11,0,8,10,6,13,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429399
  decide +kernel

theorem step396753 : Forces 13 101 14 [2,1,11,0,8,10,6,0,7,13,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step334941 : Forces 13 101 13 [2,1,11,0,8,10,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step396750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step396751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396752⟩, True.intro⟩, step396753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239492 : Forces 13 101 12 [2,1,11,0,8,10,6,0,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step334941
  decide +kernel

theorem step334942 : Forces 13 101 13 [2,1,0,11,8,10,6,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334943 : Forces 13 101 13 [2,1,12,11,8,10,6,0,7,0,5,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step334944 : Forces 13 101 13 [2,1,0,11,8,10,6,12,7,0,5,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step334945 : Forces 13 101 13 [2,1,0,11,8,10,6,0,7,12,5,4] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step239493 : Forces 13 101 12 [2,1,0,11,8,10,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334944⟩, True.intro⟩, step334945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239494 : Forces 13 101 12 [2,1,0,0,8,10,6,11,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step239495 : Forces 13 101 12 [2,1,0,0,8,10,6,0,7,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step157096 : Forces 13 101 11 [2,1,0,0,8,10,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step239491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239492⟩, step239493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239494⟩, True.intro⟩, step239495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239496 : Forces 13 101 12 [2,1,0,0,8,0,6,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step396754 : Forces 13 101 14 [2,1,11,0,8,0,6,10,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step443359 : Forces 13 101 16 [2,1,11,13,8,0,6,10,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step443360 : Forces 13 101 16 [2,1,11,13,8,15,6,10,7,0,5,4] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step443361 : Forces 13 101 16 [2,1,11,13,8,0,6,10,7,15,5,4] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step429400 : Forces 13 101 15 [2,1,11,13,8,0,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step443359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396755 : Forces 13 101 14 [2,1,11,13,8,0,6,10,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429400
  decide +kernel

theorem step443362 : Forces 13 101 16 [2,1,11,0,8,13,6,10,7,0,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443363 : Forces 13 101 16 [2,1,11,15,8,13,6,10,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step443364 : Forces 13 101 16 [2,1,11,0,8,13,6,10,7,15,5,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step429401 : Forces 13 101 15 [2,1,11,0,8,13,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step443362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step396756 : Forces 13 101 14 [2,1,11,0,8,13,6,10,7,0,5,4] [] Required := by
  refine advance 0 3 ?_ step429401
  decide +kernel

theorem step396757 : Forces 13 101 14 [2,1,11,0,8,0,6,10,7,13,5,4] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step334946 : Forces 13 101 13 [2,1,11,0,8,0,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step396754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step396755⟩, True.intro⟩, step396756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239497 : Forces 13 101 12 [2,1,11,0,8,0,6,10,7,0,5,4] [] Required := by
  refine advance 1 3 ?_ step334946
  decide +kernel

theorem step334947 : Forces 13 101 13 [2,1,0,11,8,0,6,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step334948 : Forces 13 101 13 [2,1,12,11,8,0,6,10,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step396758 : Forces 13 101 14 [2,1,0,11,8,12,6,10,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396759 : Forces 13 101 14 [2,1,13,11,8,12,6,10,7,0,5,4] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step396760 : Forces 13 101 14 [2,1,0,11,8,12,6,10,7,13,5,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step334949 : Forces 13 101 13 [2,1,0,11,8,12,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step396758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334950 : Forces 13 101 13 [2,1,0,11,8,0,6,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239498 : Forces 13 101 12 [2,1,0,11,8,0,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step334947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334948⟩, True.intro⟩, True.intro⟩, step334949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239499 : Forces 13 101 12 [2,1,0,0,8,11,6,10,7,0,5,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step239500 : Forces 13 101 12 [2,1,0,0,8,0,6,10,7,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157097 : Forces 13 101 11 [2,1,0,0,8,0,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step239496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239497⟩, step239498⟩, True.intro⟩, step239499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239501 : Forces 13 101 12 [2,1,0,0,8,0,6,0,7,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step239502 : Forces 13 101 12 [2,1,11,0,8,0,6,0,7,10,5,4] [] Required := by
  refine priced 9999 [(714,p 0x2a4a0e3c731458a41852082902),(2143,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step239503 : Forces 13 101 12 [2,1,0,11,8,0,6,0,7,10,5,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step239504 : Forces 13 101 12 [2,1,0,0,8,11,6,0,7,10,5,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step239505 : Forces 13 101 12 [2,1,0,0,8,0,6,11,7,10,5,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step157098 : Forces 13 101 11 [2,1,0,0,8,0,6,0,7,10,5,4] [] Required := by
  refine splitGap ?_ step239501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239502⟩, step239503⟩, True.intro⟩, step239504⟩, True.intro⟩, step239505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93698 : Forces 13 101 10 [2,1,0,0,8,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step157093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157094⟩, step157095⟩, True.intro⟩, step157096⟩, True.intro⟩, step157097⟩, True.intro⟩, step157098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45511 : Forces 13 101 9 [2,1,0,0,8,0,6,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93698
  decide +kernel

theorem step157099 : Forces 13 101 11 [2,1,0,0,0,8,6,0,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step157100 : Forces 13 101 11 [2,1,10,0,0,8,6,0,7,0,5,4] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(1428,p 0x52942108162108),(1429,p 0x8420294a)] ?_
  decide +kernel

theorem step239506 : Forces 13 101 12 [2,1,0,10,0,8,6,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step239507 : Forces 13 101 12 [2,1,11,10,0,8,6,0,7,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334951 : Forces 13 101 13 [2,1,0,10,11,8,6,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334952 : Forces 13 101 13 [2,1,12,10,11,8,6,0,7,0,5,4] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step334953 : Forces 13 101 13 [2,1,0,10,11,8,6,12,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step334954 : Forces 13 101 13 [2,1,0,10,11,8,6,0,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step239508 : Forces 13 101 12 [2,1,0,10,11,8,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334953⟩, True.intro⟩, step334954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334955 : Forces 13 101 13 [2,1,0,10,0,8,6,11,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334956 : Forces 13 101 13 [2,1,12,10,0,8,6,11,7,0,5,4] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step396761 : Forces 13 101 14 [2,1,0,10,12,8,6,11,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396762 : Forces 13 101 14 [2,1,13,10,12,8,6,11,7,0,5,4] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step396763 : Forces 13 101 14 [2,1,0,10,12,8,6,11,7,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step334957 : Forces 13 101 13 [2,1,0,10,12,8,6,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step396761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334958 : Forces 13 101 13 [2,1,0,10,0,8,6,11,7,12,5,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step239509 : Forces 13 101 12 [2,1,0,10,0,8,6,11,7,0,5,4] [] Required := by
  refine splitGap ?_ step334955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334956⟩, True.intro⟩, step334957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239510 : Forces 13 101 12 [2,1,0,10,0,8,6,0,7,11,5,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step157101 : Forces 13 101 11 [2,1,0,10,0,8,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step239506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239507⟩, True.intro⟩, step239508⟩, True.intro⟩, True.intro⟩, step239509⟩, True.intro⟩, step239510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239511 : Forces 13 101 12 [2,1,0,0,10,8,6,0,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step239512 : Forces 13 101 12 [2,1,11,0,10,8,6,0,7,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334959 : Forces 13 101 13 [2,1,0,11,10,8,6,0,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step334960 : Forces 13 101 13 [2,1,12,11,10,8,6,0,7,0,5,4] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step334961 : Forces 13 101 13 [2,1,0,11,10,8,6,12,7,0,5,4] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step334962 : Forces 13 101 13 [2,1,0,11,10,8,6,0,7,12,5,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step239513 : Forces 13 101 12 [2,1,0,11,10,8,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step334959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334961⟩, True.intro⟩, step334962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239514 : Forces 13 101 12 [2,1,0,0,10,8,6,11,7,0,5,4] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step239515 : Forces 13 101 12 [2,1,0,0,10,8,6,0,7,11,5,4] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step157102 : Forces 13 101 11 [2,1,0,0,10,8,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step239511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239512⟩, step239513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239514⟩, True.intro⟩, step239515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239516 : Forces 13 101 12 [2,1,0,0,0,8,6,10,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239517 : Forces 13 101 12 [2,1,11,0,0,8,6,10,7,0,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step334963 : Forces 13 101 13 [2,1,0,11,0,8,6,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334964 : Forces 13 101 13 [2,1,12,11,0,8,6,10,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step334965 : Forces 13 101 13 [2,1,0,11,12,8,6,10,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step334966 : Forces 13 101 13 [2,1,0,11,0,8,6,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239518 : Forces 13 101 12 [2,1,0,11,0,8,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step334963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334964⟩, True.intro⟩, step334965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334967 : Forces 13 101 13 [2,1,0,0,11,8,6,10,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step334968 : Forces 13 101 13 [2,1,12,0,11,8,6,10,7,0,5,4] [] Required := by
  refine priced 10000 [(3333,p 0xc5282108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step334969 : Forces 13 101 13 [2,1,0,12,11,8,6,10,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step334970 : Forces 13 101 13 [2,1,0,0,11,8,6,10,7,12,5,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step239519 : Forces 13 101 12 [2,1,0,0,11,8,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step334967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334968⟩, step334969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239520 : Forces 13 101 12 [2,1,0,0,0,8,6,10,7,11,5,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step157103 : Forces 13 101 11 [2,1,0,0,0,8,6,10,7,0,5,4] [] Required := by
  refine splitGap ?_ step239516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239517⟩, step239518⟩, step239519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157104 : Forces 13 101 11 [2,1,0,0,0,8,6,0,7,10,5,4] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step93699 : Forces 13 101 10 [2,1,0,0,0,8,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step157099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157100⟩, step157101⟩, step157102⟩, True.intro⟩, True.intro⟩, step157103⟩, True.intro⟩, step157104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45512 : Forces 13 101 9 [2,1,0,0,0,8,6,0,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93699
  decide +kernel

theorem step157105 : Forces 13 101 11 [2,1,0,0,0,0,6,8,7,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step157106 : Forces 13 101 11 [2,1,10,0,0,0,6,8,7,0,5,4] [] Required := by
  refine priced 9998 [(714,p 0x19314918a40b51c9a268a41852082902),(2143,p 0xa5287962108)] ?_
  decide +kernel

theorem step239521 : Forces 13 101 12 [2,1,0,10,0,0,6,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step239522 : Forces 13 101 12 [2,1,11,10,0,0,6,8,7,0,5,4] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step239523 : Forces 13 101 12 [2,1,0,10,11,0,6,8,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step334971 : Forces 13 101 13 [2,1,0,10,0,11,6,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334972 : Forces 13 101 13 [2,1,12,10,0,11,6,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step396764 : Forces 13 101 14 [2,1,0,10,12,11,6,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396765 : Forces 13 101 14 [2,1,13,10,12,11,6,8,7,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step396766 : Forces 13 101 14 [2,1,0,10,12,11,6,8,7,13,5,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step334973 : Forces 13 101 13 [2,1,0,10,12,11,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step396764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334974 : Forces 13 101 13 [2,1,0,10,0,11,6,8,7,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step239524 : Forces 13 101 12 [2,1,0,10,0,11,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step334971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334972⟩, True.intro⟩, step334973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239525 : Forces 13 101 12 [2,1,0,10,0,0,6,8,7,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step157107 : Forces 13 101 11 [2,1,0,10,0,0,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step239521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239522⟩, True.intro⟩, step239523⟩, step239524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239526 : Forces 13 101 12 [2,1,0,0,10,0,6,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step239527 : Forces 13 101 12 [2,1,11,0,10,0,6,8,7,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step239528 : Forces 13 101 12 [2,1,0,11,10,0,6,8,7,0,5,4] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step239529 : Forces 13 101 12 [2,1,0,0,10,11,6,8,7,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step239530 : Forces 13 101 12 [2,1,0,0,10,0,6,8,7,11,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step157108 : Forces 13 101 11 [2,1,0,0,10,0,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step239526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239527⟩, step239528⟩, True.intro⟩, step239529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239531 : Forces 13 101 12 [2,1,0,0,0,10,6,8,7,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step239532 : Forces 13 101 12 [2,1,11,0,0,10,6,8,7,0,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step334975 : Forces 13 101 13 [2,1,0,11,0,10,6,8,7,0,5,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step334976 : Forces 13 101 13 [2,1,12,11,0,10,6,8,7,0,5,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step396767 : Forces 13 101 14 [2,1,0,11,12,10,6,8,7,0,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step396768 : Forces 13 101 14 [2,1,13,11,12,10,6,8,7,0,5,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step396769 : Forces 13 101 14 [2,1,0,11,12,10,6,8,7,13,5,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step334977 : Forces 13 101 13 [2,1,0,11,12,10,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step396767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step396768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step396769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step334978 : Forces 13 101 13 [2,1,0,11,0,10,6,8,7,12,5,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step239533 : Forces 13 101 12 [2,1,0,11,0,10,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step334975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step334976⟩, True.intro⟩, step334977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step334978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step239534 : Forces 13 101 12 [2,1,0,0,11,10,6,8,7,0,5,4] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step239535 : Forces 13 101 12 [2,1,0,0,0,10,6,8,7,11,5,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step157109 : Forces 13 101 11 [2,1,0,0,0,10,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step239531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step239532⟩, step239533⟩, step239534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step239535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157110 : Forces 13 101 11 [2,1,0,0,0,0,6,8,7,10,5,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step93700 : Forces 13 101 10 [2,1,0,0,0,0,6,8,7,0,5,4] [] Required := by
  refine splitGap ?_ step157105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157106⟩, step157107⟩, step157108⟩, step157109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45513 : Forces 13 101 9 [2,1,0,0,0,0,6,8,7,0,5,4] [] Required := by
  refine advance 10 12 ?_ step93700
  decide +kernel

theorem step45514 : Forces 13 101 9 [2,1,0,0,0,0,6,0,7,8,5,4] [] Required := by
  refine priced 9 [(1,p 0xa9283913cd24418820c2),(1,p 0x990838f34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step20062 : Forces 13 101 8 [2,1,0,0,0,0,6,0,7,0,5,4] [] Required := by
  refine splitGap ?_ step45508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45509⟩, step45510⟩, step45511⟩, step45512⟩, True.intro⟩, step45513⟩, True.intro⟩, step45514⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
