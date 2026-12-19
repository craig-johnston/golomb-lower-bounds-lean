import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44157 : Forces 13 101 9 [2,1,0,0,0,0,6,0,7,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step44158 : Forces 13 101 9 [2,1,8,0,0,0,6,0,7,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step154596 : Forces 13 101 11 [2,1,0,8,0,0,6,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step154597 : Forces 13 101 11 [2,1,10,8,0,0,6,0,7,0,4,5] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step236323 : Forces 13 101 12 [2,1,0,8,10,0,6,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step236324 : Forces 13 101 12 [2,1,11,8,10,0,6,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step331922 : Forces 13 101 13 [2,1,0,8,10,11,6,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331923 : Forces 13 101 13 [2,1,12,8,10,11,6,0,7,0,4,5] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step331924 : Forces 13 101 13 [2,1,0,8,10,11,6,12,7,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331925 : Forces 13 101 13 [2,1,0,8,10,11,6,0,7,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step236325 : Forces 13 101 12 [2,1,0,8,10,11,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331924⟩, True.intro⟩, step331925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236326 : Forces 13 101 12 [2,1,0,8,10,0,6,11,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step236327 : Forces 13 101 12 [2,1,0,8,10,0,6,0,7,11,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step154598 : Forces 13 101 11 [2,1,0,8,10,0,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step236323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236324⟩, True.intro⟩, True.intro⟩, step236325⟩, True.intro⟩, step236326⟩, True.intro⟩, step236327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236328 : Forces 13 101 12 [2,1,0,8,0,10,6,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236329 : Forces 13 101 12 [2,1,11,8,0,10,6,0,7,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step331926 : Forces 13 101 13 [2,1,0,8,11,10,6,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331927 : Forces 13 101 13 [2,1,12,8,11,10,6,0,7,0,4,5] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step331928 : Forces 13 101 13 [2,1,0,8,11,10,6,12,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step331929 : Forces 13 101 13 [2,1,0,8,11,10,6,0,7,12,4,5] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step236330 : Forces 13 101 12 [2,1,0,8,11,10,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331928⟩, True.intro⟩, step331929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331930 : Forces 13 101 13 [2,1,0,8,0,10,6,11,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331931 : Forces 13 101 13 [2,1,12,8,0,10,6,11,7,0,4,5] [] Required := by
  refine priced 3 [(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step331932 : Forces 13 101 13 [2,1,0,8,12,10,6,11,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step331933 : Forces 13 101 13 [2,1,0,8,0,10,6,11,7,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236331 : Forces 13 101 12 [2,1,0,8,0,10,6,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step331930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331931⟩, True.intro⟩, step331932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236332 : Forces 13 101 12 [2,1,0,8,0,10,6,0,7,11,4,5] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step154599 : Forces 13 101 11 [2,1,0,8,0,10,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step236328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236329⟩, True.intro⟩, step236330⟩, True.intro⟩, True.intro⟩, step236331⟩, True.intro⟩, step236332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236333 : Forces 13 101 12 [2,1,0,8,0,0,6,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step236334 : Forces 13 101 12 [2,1,11,8,0,0,6,10,7,0,4,5] [] Required := by
  refine priced 10 [(1,p 0xc98a4913c52902946),(1,p 0xc94a4913c52902946)] ?_
  decide +kernel

theorem step236335 : Forces 13 101 12 [2,1,0,8,11,0,6,10,7,0,4,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step236336 : Forces 13 101 12 [2,1,0,8,0,11,6,10,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step236337 : Forces 13 101 12 [2,1,0,8,0,0,6,10,7,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step154600 : Forces 13 101 11 [2,1,0,8,0,0,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step236333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236334⟩, True.intro⟩, step236335⟩, step236336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154601 : Forces 13 101 11 [2,1,0,8,0,0,6,0,7,10,4,5] [] Required := by
  refine priced 33 [(1,p 0x64c41c9a239482c518828c2),(4,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step91218 : Forces 13 101 10 [2,1,0,8,0,0,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step154596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154597⟩, True.intro⟩, step154598⟩, step154599⟩, True.intro⟩, step154600⟩, True.intro⟩, step154601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44159 : Forces 13 101 9 [2,1,0,8,0,0,6,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91218
  decide +kernel

theorem step154602 : Forces 13 101 11 [2,1,0,0,8,0,6,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step331934 : Forces 13 101 13 [2,1,10,0,8,0,6,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step331935 : Forces 13 101 13 [2,1,10,12,8,0,6,0,7,0,4,5] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step428899 : Forces 13 101 15 [2,1,10,0,8,12,6,0,7,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step428900 : Forces 13 101 15 [2,1,10,14,8,12,6,0,7,0,4,5] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step428901 : Forces 13 101 15 [2,1,10,0,8,12,6,14,7,0,4,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step428902 : Forces 13 101 15 [2,1,10,0,8,12,6,0,7,14,4,5] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step395561 : Forces 13 101 14 [2,1,10,0,8,12,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step428899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428901⟩, True.intro⟩, step428902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331936 : Forces 13 101 13 [2,1,10,0,8,12,6,0,7,0,4,5] [] Required := by
  refine advance 0 3 ?_ step395561
  decide +kernel

theorem step428903 : Forces 13 101 15 [2,1,10,0,8,0,6,12,7,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step428904 : Forces 13 101 15 [2,1,10,14,8,0,6,12,7,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step443153 : Forces 13 101 16 [2,1,10,0,8,14,6,12,7,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443154 : Forces 13 101 16 [2,1,10,15,8,14,6,12,7,0,4,5] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step443155 : Forces 13 101 16 [2,1,10,0,8,14,6,12,7,15,4,5] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step428905 : Forces 13 101 15 [2,1,10,0,8,14,6,12,7,0,4,5] [] Required := by
  refine splitGap ?_ step443153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428906 : Forces 13 101 15 [2,1,10,0,8,0,6,12,7,14,4,5] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step395562 : Forces 13 101 14 [2,1,10,0,8,0,6,12,7,0,4,5] [] Required := by
  refine splitGap ?_ step428903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428904⟩, True.intro⟩, step428905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331937 : Forces 13 101 13 [2,1,10,0,8,0,6,12,7,0,4,5] [] Required := by
  refine advance 0 3 ?_ step395562
  decide +kernel

theorem step331938 : Forces 13 101 13 [2,1,10,0,8,0,6,0,7,12,4,5] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c631458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step236338 : Forces 13 101 12 [2,1,10,0,8,0,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step331935⟩, True.intro⟩, step331936⟩, True.intro⟩, step331937⟩, True.intro⟩, step331938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154603 : Forces 13 101 11 [2,1,10,0,8,0,6,0,7,0,4,5] [] Required := by
  refine advance 1 3 ?_ step236338
  decide +kernel

theorem step236339 : Forces 13 101 12 [2,1,0,10,8,0,6,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step236340 : Forces 13 101 12 [2,1,11,10,8,0,6,0,7,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step331939 : Forces 13 101 13 [2,1,0,10,8,11,6,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331940 : Forces 13 101 13 [2,1,12,10,8,11,6,0,7,0,4,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step331941 : Forces 13 101 13 [2,1,0,10,8,11,6,12,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step331942 : Forces 13 101 13 [2,1,0,10,8,11,6,0,7,12,4,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step236341 : Forces 13 101 12 [2,1,0,10,8,11,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331941⟩, True.intro⟩, step331942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236342 : Forces 13 101 12 [2,1,0,10,8,0,6,11,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step236343 : Forces 13 101 12 [2,1,0,10,8,0,6,0,7,11,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step154604 : Forces 13 101 11 [2,1,0,10,8,0,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step236339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236340⟩, True.intro⟩, True.intro⟩, step236341⟩, True.intro⟩, step236342⟩, True.intro⟩, step236343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236344 : Forces 13 101 12 [2,1,0,0,8,10,6,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step395563 : Forces 13 101 14 [2,1,11,0,8,10,6,0,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step395564 : Forces 13 101 14 [2,1,11,13,8,10,6,0,7,0,4,5] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step443156 : Forces 13 101 16 [2,1,11,0,8,10,6,13,7,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443157 : Forces 13 101 16 [2,1,11,15,8,10,6,13,7,0,4,5] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step443158 : Forces 13 101 16 [2,1,11,0,8,10,6,13,7,15,4,5] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step428907 : Forces 13 101 15 [2,1,11,0,8,10,6,13,7,0,4,5] [] Required := by
  refine splitGap ?_ step443156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395565 : Forces 13 101 14 [2,1,11,0,8,10,6,13,7,0,4,5] [] Required := by
  refine advance 0 3 ?_ step428907
  decide +kernel

theorem step395566 : Forces 13 101 14 [2,1,11,0,8,10,6,0,7,13,4,5] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step331943 : Forces 13 101 13 [2,1,11,0,8,10,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step395563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395565⟩, True.intro⟩, step395566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236345 : Forces 13 101 12 [2,1,11,0,8,10,6,0,7,0,4,5] [] Required := by
  refine advance 1 3 ?_ step331943
  decide +kernel

theorem step331944 : Forces 13 101 13 [2,1,0,11,8,10,6,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331945 : Forces 13 101 13 [2,1,12,11,8,10,6,0,7,0,4,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step331946 : Forces 13 101 13 [2,1,0,11,8,10,6,12,7,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step331947 : Forces 13 101 13 [2,1,0,11,8,10,6,0,7,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step236346 : Forces 13 101 12 [2,1,0,11,8,10,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331946⟩, True.intro⟩, step331947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236347 : Forces 13 101 12 [2,1,0,0,8,10,6,11,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step236348 : Forces 13 101 12 [2,1,0,0,8,10,6,0,7,11,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step154605 : Forces 13 101 11 [2,1,0,0,8,10,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step236344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236345⟩, step236346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236347⟩, True.intro⟩, step236348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236349 : Forces 13 101 12 [2,1,0,0,8,0,6,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step395567 : Forces 13 101 14 [2,1,11,0,8,0,6,10,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step395568 : Forces 13 101 14 [2,1,11,13,8,0,6,10,7,0,4,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c83143188)] ?_
  decide +kernel

theorem step443159 : Forces 13 101 16 [2,1,11,0,8,13,6,10,7,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443160 : Forces 13 101 16 [2,1,11,15,8,13,6,10,7,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step443161 : Forces 13 101 16 [2,1,11,0,8,13,6,10,7,15,4,5] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step428908 : Forces 13 101 15 [2,1,11,0,8,13,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step443159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395569 : Forces 13 101 14 [2,1,11,0,8,13,6,10,7,0,4,5] [] Required := by
  refine advance 0 3 ?_ step428908
  decide +kernel

theorem step395570 : Forces 13 101 14 [2,1,11,0,8,0,6,10,7,13,4,5] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step331948 : Forces 13 101 13 [2,1,11,0,8,0,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step395567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395568⟩, True.intro⟩, step395569⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236350 : Forces 13 101 12 [2,1,11,0,8,0,6,10,7,0,4,5] [] Required := by
  refine advance 1 3 ?_ step331948
  decide +kernel

theorem step236351 : Forces 13 101 12 [2,1,0,11,8,0,6,10,7,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step236352 : Forces 13 101 12 [2,1,0,0,8,11,6,10,7,0,4,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step236353 : Forces 13 101 12 [2,1,0,0,8,0,6,10,7,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step154606 : Forces 13 101 11 [2,1,0,0,8,0,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step236349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236350⟩, step236351⟩, True.intro⟩, step236352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154607 : Forces 13 101 11 [2,1,0,0,8,0,6,0,7,10,4,5] [] Required := by
  refine priced 33 [(1,p 0x64b41c990628f2c518828c2),(3,p 0x4c941c78e628b24418818c2),(3,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step91219 : Forces 13 101 10 [2,1,0,0,8,0,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step154602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154603⟩, step154604⟩, True.intro⟩, step154605⟩, True.intro⟩, step154606⟩, True.intro⟩, step154607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44160 : Forces 13 101 9 [2,1,0,0,8,0,6,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91219
  decide +kernel

theorem step154608 : Forces 13 101 11 [2,1,0,0,0,8,6,0,7,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step154609 : Forces 13 101 11 [2,1,10,0,0,8,6,0,7,0,4,5] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(1428,p 0x52942108162108),(1429,p 0x8420294a)] ?_
  decide +kernel

theorem step236354 : Forces 13 101 12 [2,1,0,10,0,8,6,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step236355 : Forces 13 101 12 [2,1,11,10,0,8,6,0,7,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step331949 : Forces 13 101 13 [2,1,0,10,11,8,6,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331950 : Forces 13 101 13 [2,1,12,10,11,8,6,0,7,0,4,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step331951 : Forces 13 101 13 [2,1,0,10,11,8,6,12,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step331952 : Forces 13 101 13 [2,1,0,10,11,8,6,0,7,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step236356 : Forces 13 101 12 [2,1,0,10,11,8,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331951⟩, True.intro⟩, step331952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331953 : Forces 13 101 13 [2,1,0,10,0,8,6,11,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331954 : Forces 13 101 13 [2,1,12,10,0,8,6,11,7,0,4,5] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step395571 : Forces 13 101 14 [2,1,0,10,12,8,6,11,7,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step395572 : Forces 13 101 14 [2,1,13,10,12,8,6,11,7,0,4,5] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step395573 : Forces 13 101 14 [2,1,0,10,12,8,6,11,7,13,4,5] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step331955 : Forces 13 101 13 [2,1,0,10,12,8,6,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step395571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331956 : Forces 13 101 13 [2,1,0,10,0,8,6,11,7,12,4,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step236357 : Forces 13 101 12 [2,1,0,10,0,8,6,11,7,0,4,5] [] Required := by
  refine splitGap ?_ step331953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331954⟩, True.intro⟩, step331955⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236358 : Forces 13 101 12 [2,1,0,10,0,8,6,0,7,11,4,5] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step154610 : Forces 13 101 11 [2,1,0,10,0,8,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step236354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236355⟩, True.intro⟩, step236356⟩, True.intro⟩, True.intro⟩, step236357⟩, True.intro⟩, step236358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236359 : Forces 13 101 12 [2,1,0,0,10,8,6,0,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step236360 : Forces 13 101 12 [2,1,11,0,10,8,6,0,7,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step331957 : Forces 13 101 13 [2,1,0,11,10,8,6,0,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331958 : Forces 13 101 13 [2,1,12,11,10,8,6,0,7,0,4,5] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step331959 : Forces 13 101 13 [2,1,0,11,10,8,6,12,7,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step331960 : Forces 13 101 13 [2,1,0,11,10,8,6,0,7,12,4,5] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step236361 : Forces 13 101 12 [2,1,0,11,10,8,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step331957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331959⟩, True.intro⟩, step331960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236362 : Forces 13 101 12 [2,1,0,0,10,8,6,11,7,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step236363 : Forces 13 101 12 [2,1,0,0,10,8,6,0,7,11,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step154611 : Forces 13 101 11 [2,1,0,0,10,8,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step236359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236360⟩, step236361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236362⟩, True.intro⟩, step236363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236364 : Forces 13 101 12 [2,1,0,0,0,8,6,10,7,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step236365 : Forces 13 101 12 [2,1,11,0,0,8,6,10,7,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step331961 : Forces 13 101 13 [2,1,0,11,0,8,6,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step331962 : Forces 13 101 13 [2,1,12,11,0,8,6,10,7,0,4,5] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step331963 : Forces 13 101 13 [2,1,0,11,12,8,6,10,7,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step331964 : Forces 13 101 13 [2,1,0,11,0,8,6,10,7,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step236366 : Forces 13 101 12 [2,1,0,11,0,8,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step331961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331962⟩, True.intro⟩, step331963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331965 : Forces 13 101 13 [2,1,0,0,11,8,6,10,7,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331966 : Forces 13 101 13 [2,1,12,0,11,8,6,10,7,0,4,5] [] Required := by
  refine priced 10000 [(3333,p 0xc5282108),(6667,p 0x2108)] ?_
  decide +kernel

theorem step331967 : Forces 13 101 13 [2,1,0,12,11,8,6,10,7,0,4,5] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step331968 : Forces 13 101 13 [2,1,0,0,11,8,6,10,7,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step236367 : Forces 13 101 12 [2,1,0,0,11,8,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step331965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331966⟩, step331967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236368 : Forces 13 101 12 [2,1,0,0,0,8,6,10,7,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step154612 : Forces 13 101 11 [2,1,0,0,0,8,6,10,7,0,4,5] [] Required := by
  refine splitGap ?_ step236364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236365⟩, step236366⟩, step236367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154613 : Forces 13 101 11 [2,1,0,0,0,8,6,0,7,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step91220 : Forces 13 101 10 [2,1,0,0,0,8,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step154608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154609⟩, step154610⟩, step154611⟩, True.intro⟩, True.intro⟩, step154612⟩, True.intro⟩, step154613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44161 : Forces 13 101 9 [2,1,0,0,0,8,6,0,7,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91220
  decide +kernel

theorem step44162 : Forces 13 101 9 [2,1,0,0,0,0,6,8,7,0,4,5] [] Required := by
  refine priced 9999 [(500,p 0x326292314816a3934cf2c518828c2),(333,p 0x326292314816a39344f2c518828c2),(167,p 0xc96a4933cb24418820c2),(500,p 0xf2c91c318818c2),(333,p 0x2108)] ?_
  decide +kernel

theorem step44163 : Forces 13 101 9 [2,1,0,0,0,0,6,0,7,8,4,5] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19678 : Forces 13 101 8 [2,1,0,0,0,0,6,0,7,0,4,5] [] Required := by
  refine splitGap ?_ step44157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44158⟩, step44159⟩, step44160⟩, step44161⟩, True.intro⟩, step44162⟩, True.intro⟩, step44163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44164 : Forces 13 101 9 [2,1,0,0,0,0,6,0,0,7,4,5] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step44165 : Forces 13 101 9 [2,1,8,0,0,0,6,0,0,7,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step154614 : Forces 13 101 11 [2,1,0,8,0,0,6,0,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step154615 : Forces 13 101 11 [2,1,10,8,0,0,6,0,0,7,4,5] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step331969 : Forces 13 101 13 [2,1,0,8,10,0,6,0,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step331970 : Forces 13 101 13 [2,1,12,8,10,0,6,0,0,7,4,5] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step331971 : Forces 13 101 13 [2,1,0,8,10,12,6,0,0,7,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step331972 : Forces 13 101 13 [2,1,0,8,10,0,6,12,0,7,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step395574 : Forces 13 101 14 [2,1,0,8,10,0,6,0,12,7,4,5] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step395575 : Forces 13 101 14 [2,1,13,8,10,0,6,0,12,7,4,5] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step395576 : Forces 13 101 14 [2,1,0,8,10,13,6,0,12,7,4,5] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step395577 : Forces 13 101 14 [2,1,0,8,10,0,6,13,12,7,4,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step331973 : Forces 13 101 13 [2,1,0,8,10,0,6,0,12,7,4,5] [] Required := by
  refine splitGap ?_ step395574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395575⟩, True.intro⟩, True.intro⟩, step395576⟩, True.intro⟩, step395577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step236369 : Forces 13 101 12 [2,1,0,8,10,0,6,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step331969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331970⟩, True.intro⟩, True.intro⟩, step331971⟩, True.intro⟩, step331972⟩, step331973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154616 : Forces 13 101 11 [2,1,0,8,10,0,6,0,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step236369
  decide +kernel

theorem step154617 : Forces 13 101 11 [2,1,0,8,0,10,6,0,0,7,4,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step154618 : Forces 13 101 11 [2,1,0,8,0,0,6,10,0,7,4,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step154619 : Forces 13 101 11 [2,1,0,8,0,0,6,0,10,7,4,5] [] Required := by
  refine priced 4 [(1,p 0x4c841c79a294824318818c2),(1,p 0x21081a294a)] ?_
  decide +kernel

theorem step91221 : Forces 13 101 10 [2,1,0,8,0,0,6,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step154614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154615⟩, True.intro⟩, step154616⟩, step154617⟩, True.intro⟩, step154618⟩, step154619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44166 : Forces 13 101 9 [2,1,0,8,0,0,6,0,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step91221
  decide +kernel

theorem step154620 : Forces 13 101 11 [2,1,0,0,8,0,6,0,0,7,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step154621 : Forces 13 101 11 [2,1,10,0,8,0,6,0,0,7,4,5] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step331974 : Forces 13 101 13 [2,1,0,10,8,0,6,0,0,7,4,5] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step331975 : Forces 13 101 13 [2,1,12,10,8,0,6,0,0,7,4,5] [] Required := by
  refine priced 10001 [(1667,p 0x65121071e398a),(3333,p 0x1344841c318c)] ?_
  decide +kernel

theorem step331976 : Forces 13 101 13 [2,1,0,10,8,12,6,0,0,7,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step331977 : Forces 13 101 13 [2,1,0,10,8,0,6,12,0,7,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331978 : Forces 13 101 13 [2,1,0,10,8,0,6,0,12,7,4,5] [] Required := by
  refine priced 5002 [(278,p 0x325a0e44831439882c518828c2),(833,p 0x1121071e318a1c318818c2),(278,p 0x8420318c)] ?_
  decide +kernel

theorem step236370 : Forces 13 101 12 [2,1,0,10,8,0,6,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step331974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331975⟩, True.intro⟩, True.intro⟩, step331976⟩, True.intro⟩, step331977⟩, step331978⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154622 : Forces 13 101 11 [2,1,0,10,8,0,6,0,0,7,4,5] [] Required := by
  refine advance 9 11 ?_ step236370
  decide +kernel

theorem step154623 : Forces 13 101 11 [2,1,0,0,8,10,6,0,0,7,4,5] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step154624 : Forces 13 101 11 [2,1,0,0,8,0,6,10,0,7,4,5] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step154625 : Forces 13 101 11 [2,1,0,0,8,0,6,0,10,7,4,5] [] Required := by
  refine priced 33 [(1,p 0x64b41c990628f2c518828c2),(3,p 0x4c941c78e628b24418818c2),(3,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step91222 : Forces 13 101 10 [2,1,0,0,8,0,6,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step154620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154621⟩, step154622⟩, True.intro⟩, step154623⟩, True.intro⟩, step154624⟩, step154625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44167 : Forces 13 101 9 [2,1,0,0,8,0,6,0,0,7,4,5] [] Required := by
  refine advance 10 12 ?_ step91222
  decide +kernel

theorem step44168 : Forces 13 101 9 [2,1,0,0,0,8,6,0,0,7,4,5] [] Required := by
  refine priced 9 [(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a2420e3491c318818c2),(2,p 0x132108162108)] ?_
  decide +kernel

theorem step44169 : Forces 13 101 9 [2,1,0,0,0,0,6,8,0,7,4,5] [] Required := by
  refine priced 10004 [(667,p 0x19312816939344f2c518828c2),(2000,p 0x94a479648e18c4),(1333,p 0x162108)] ?_
  decide +kernel

theorem step44170 : Forces 13 101 9 [2,1,0,0,0,0,6,0,8,7,4,5] [] Required := by
  refine priced 9999 [(588,p 0xc94839144f2c518820c2),(588,p 0xa9083913cd24418820c2),(589,p 0x890838f34b1c318818c2)] ?_
  decide +kernel

theorem step19679 : Forces 13 101 8 [2,1,0,0,0,0,6,0,0,7,4,5] [] Required := by
  refine splitGap ?_ step44164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44165⟩, step44166⟩, step44167⟩, step44168⟩, True.intro⟩, step44169⟩, step44170⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19680 : Forces 13 101 8 [2,1,0,0,0,0,0,6,0,0,4,5] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step19681 : Forces 13 101 8 [2,1,7,0,0,0,0,6,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x1525291e6962108)] ?_
  decide +kernel

end Pure13L101
