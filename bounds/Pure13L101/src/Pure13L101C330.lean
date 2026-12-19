import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step110357 : Forces 13 101 11 [1,4,0,0,0,2,0,8,7,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110358 : Forces 13 101 11 [1,4,10,0,0,2,0,8,7,0,6,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step177337 : Forces 13 101 12 [1,4,0,10,0,2,0,8,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177338 : Forces 13 101 12 [1,4,11,10,0,2,0,8,7,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step265307 : Forces 13 101 13 [1,4,0,10,11,2,0,8,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step265308 : Forces 13 101 13 [1,4,12,10,11,2,0,8,7,0,6,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520a92730939439c8)] ?_
  decide +kernel

theorem step265309 : Forces 13 101 13 [1,4,0,10,11,2,12,8,7,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40b51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step265310 : Forces 13 101 13 [1,4,0,10,11,2,0,8,7,12,6,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step177339 : Forces 13 101 12 [1,4,0,10,11,2,0,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step265307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265309⟩, True.intro⟩, True.intro⟩, step265310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265311 : Forces 13 101 13 [1,4,0,10,0,2,11,8,7,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step265312 : Forces 13 101 13 [1,4,12,10,0,2,11,8,7,0,6,3] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step265313 : Forces 13 101 13 [1,4,0,10,12,2,11,8,7,0,6,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40b51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step265314 : Forces 13 101 13 [1,4,0,10,0,2,11,8,7,12,6,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step177340 : Forces 13 101 12 [1,4,0,10,0,2,11,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step265311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265312⟩, True.intro⟩, step265313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177341 : Forces 13 101 12 [1,4,0,10,0,2,0,8,7,11,6,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step110359 : Forces 13 101 11 [1,4,0,10,0,2,0,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step177337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177338⟩, True.intro⟩, step177339⟩, True.intro⟩, step177340⟩, True.intro⟩, True.intro⟩, step177341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177342 : Forces 13 101 12 [1,4,0,0,10,2,0,8,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step177343 : Forces 13 101 12 [1,4,11,0,10,2,0,8,7,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step355200 : Forces 13 101 14 [1,4,0,11,10,2,0,8,7,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step355201 : Forces 13 101 14 [1,4,13,11,10,2,0,8,7,0,6,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step355202 : Forces 13 101 14 [1,4,0,11,10,2,13,8,7,0,6,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step406942 : Forces 13 101 15 [1,4,0,11,10,2,0,8,7,13,6,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step406943 : Forces 13 101 15 [1,4,14,11,10,2,0,8,7,13,6,3] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step406944 : Forces 13 101 15 [1,4,0,11,10,2,14,8,7,13,6,3] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step355203 : Forces 13 101 14 [1,4,0,11,10,2,0,8,7,13,6,3] [] Required := by
  refine splitGap ?_ step406942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265315 : Forces 13 101 13 [1,4,0,11,10,2,0,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step355200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step355202⟩, True.intro⟩, True.intro⟩, step355203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177344 : Forces 13 101 12 [1,4,0,11,10,2,0,8,7,0,6,3] [] Required := by
  refine advance 4 6 ?_ step265315
  decide +kernel

theorem step406945 : Forces 13 101 15 [1,4,0,0,10,2,11,8,7,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step406946 : Forces 13 101 15 [1,4,14,0,10,2,11,8,7,0,6,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step406947 : Forces 13 101 15 [1,4,0,14,10,2,11,8,7,0,6,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step406948 : Forces 13 101 15 [1,4,0,0,10,2,11,8,7,14,6,3] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step355204 : Forces 13 101 14 [1,4,0,0,10,2,11,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step406945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406946⟩, step406947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265316 : Forces 13 101 13 [1,4,0,0,10,2,11,8,7,0,6,3] [] Required := by
  refine advance 5 7 ?_ step355204
  decide +kernel

theorem step177345 : Forces 13 101 12 [1,4,0,0,10,2,11,8,7,0,6,3] [] Required := by
  refine advance 4 6 ?_ step265316
  decide +kernel

theorem step355205 : Forces 13 101 14 [1,4,0,0,10,2,0,8,7,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step355206 : Forces 13 101 14 [1,4,13,0,10,2,0,8,7,11,6,3] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step406949 : Forces 13 101 15 [1,4,0,13,10,2,0,8,7,11,6,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step406950 : Forces 13 101 15 [1,4,14,13,10,2,0,8,7,11,6,3] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step406951 : Forces 13 101 15 [1,4,0,13,10,2,14,8,7,11,6,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step355207 : Forces 13 101 14 [1,4,0,13,10,2,0,8,7,11,6,3] [] Required := by
  refine splitGap ?_ step406949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355208 : Forces 13 101 14 [1,4,0,0,10,2,13,8,7,11,6,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step265317 : Forces 13 101 13 [1,4,0,0,10,2,0,8,7,11,6,3] [] Required := by
  refine splitGap ?_ step355205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step355206⟩, step355207⟩, True.intro⟩, True.intro⟩, step355208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177346 : Forces 13 101 12 [1,4,0,0,10,2,0,8,7,11,6,3] [] Required := by
  refine advance 4 6 ?_ step265317
  decide +kernel

theorem step110360 : Forces 13 101 11 [1,4,0,0,10,2,0,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step177342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177343⟩, step177344⟩, True.intro⟩, True.intro⟩, step177345⟩, True.intro⟩, True.intro⟩, step177346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177347 : Forces 13 101 12 [1,4,0,0,0,2,10,8,7,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step177348 : Forces 13 101 12 [1,4,11,0,0,2,10,8,7,0,6,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step177349 : Forces 13 101 12 [1,4,0,11,0,2,10,8,7,0,6,3] [] Required := by
  refine priced 10002 [(139,p 0xc98a48c520528e294626414834618830c2),(972,p 0x326292294822314824418820c2),(417,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step177350 : Forces 13 101 12 [1,4,0,0,11,2,10,8,7,0,6,3] [] Required := by
  refine priced 9997 [(370,p 0x64c52462902d4714a31134618830c2),(741,p 0x19314914a40d24418820c2),(370,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step177351 : Forces 13 101 12 [1,4,0,0,0,2,10,8,7,11,6,3] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step110361 : Forces 13 101 11 [1,4,0,0,0,2,10,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step177347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177348⟩, step177349⟩, step177350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110362 : Forces 13 101 11 [1,4,0,0,0,2,0,8,7,10,6,3] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step58065 : Forces 13 101 10 [1,4,0,0,0,2,0,8,7,0,6,3] [] Required := by
  refine splitGap ?_ step110357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110358⟩, step110359⟩, step110360⟩, True.intro⟩, step110361⟩, True.intro⟩, True.intro⟩, step110362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26629 : Forces 13 101 9 [1,4,0,0,0,2,0,8,7,0,6,3] [] Required := by
  refine advance 10 12 ?_ step58065
  decide +kernel

theorem step26630 : Forces 13 101 9 [1,4,0,0,0,2,0,0,7,8,6,3] [] Required := by
  refine priced 9999 [(682,p 0xaa641cc3cd24418820c2),(227,p 0xaa241cc3cd24418820c2),(682,p 0xaa241cc3cd24318818c2),(227,p 0xaa239cc3cd24318818c2),(227,p 0x99e39cc34d24318818c2)] ?_
  decide +kernel

theorem step26631 : Forces 13 101 9 [1,4,0,0,0,2,0,0,0,7,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26632 : Forces 13 101 9 [1,4,8,0,0,2,0,0,0,7,6,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step110363 : Forces 13 101 11 [1,4,0,8,0,2,0,0,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110364 : Forces 13 101 11 [1,4,10,8,0,2,0,0,0,7,6,3] [] Required := by
  refine priced 9999 [(147,p 0x32aa641cc3c62903146),(441,p 0x1955320e61e3148),(441,p 0x194d120e61a3148),(147,p 0x194d11ce61a3148),(1324,p 0x134d11ce61a2948),(147,p 0x134cf1ce61a2948)] ?_
  decide +kernel

theorem step177352 : Forces 13 101 12 [1,4,0,8,10,2,0,0,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step177353 : Forces 13 101 12 [1,4,11,8,10,2,0,0,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step177354 : Forces 13 101 12 [1,4,0,8,10,2,11,0,0,7,6,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step406952 : Forces 13 101 15 [1,4,0,8,10,2,0,11,0,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step406953 : Forces 13 101 15 [1,4,14,8,10,2,0,11,0,7,6,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step406954 : Forces 13 101 15 [1,4,0,8,10,2,14,11,0,7,6,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step433405 : Forces 13 101 16 [1,4,0,8,10,2,0,11,14,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step433406 : Forces 13 101 16 [1,4,15,8,10,2,0,11,14,7,6,3] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step433407 : Forces 13 101 16 [1,4,0,8,10,2,15,11,14,7,6,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step406955 : Forces 13 101 15 [1,4,0,8,10,2,0,11,14,7,6,3] [] Required := by
  refine splitGap ?_ step433405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355209 : Forces 13 101 14 [1,4,0,8,10,2,0,11,0,7,6,3] [] Required := by
  refine splitGap ?_ step406952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406954⟩, True.intro⟩, step406955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265318 : Forces 13 101 13 [1,4,0,8,10,2,0,11,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step355209
  decide +kernel

theorem step177355 : Forces 13 101 12 [1,4,0,8,10,2,0,11,0,7,6,3] [] Required := by
  refine advance 4 6 ?_ step265318
  decide +kernel

theorem step177356 : Forces 13 101 12 [1,4,0,8,10,2,0,0,11,7,6,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step110365 : Forces 13 101 11 [1,4,0,8,10,2,0,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step177352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177354⟩, step177355⟩, step177356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177357 : Forces 13 101 12 [1,4,0,8,0,2,10,0,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step177358 : Forces 13 101 12 [1,4,11,8,0,2,10,0,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step177359 : Forces 13 101 12 [1,4,0,8,11,2,10,0,0,7,6,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step406956 : Forces 13 101 15 [1,4,0,8,0,2,10,11,0,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step406957 : Forces 13 101 15 [1,4,14,8,0,2,10,11,0,7,6,3] [] Required := by
  refine priced 5 [(1,p 0x1725281e3148)] ?_
  decide +kernel

theorem step406958 : Forces 13 101 15 [1,4,0,8,14,2,10,11,0,7,6,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step406959 : Forces 13 101 15 [1,4,0,8,0,2,10,11,14,7,6,3] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step355210 : Forces 13 101 14 [1,4,0,8,0,2,10,11,0,7,6,3] [] Required := by
  refine splitGap ?_ step406956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406957⟩, True.intro⟩, step406958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265319 : Forces 13 101 13 [1,4,0,8,0,2,10,11,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step355210
  decide +kernel

theorem step177360 : Forces 13 101 12 [1,4,0,8,0,2,10,11,0,7,6,3] [] Required := by
  refine advance 5 7 ?_ step265319
  decide +kernel

theorem step177361 : Forces 13 101 12 [1,4,0,8,0,2,10,0,11,7,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x2a420e21061e314824418820c2),(833,p 0x8420314a),(833,p 0x4210)] ?_
  decide +kernel

theorem step110366 : Forces 13 101 11 [1,4,0,8,0,2,10,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step177357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177358⟩, True.intro⟩, step177359⟩, True.intro⟩, True.intro⟩, step177360⟩, step177361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177362 : Forces 13 101 12 [1,4,0,8,0,2,0,10,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177363 : Forces 13 101 12 [1,4,11,8,0,2,0,10,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step177364 : Forces 13 101 12 [1,4,0,8,11,2,0,10,0,7,6,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step177365 : Forces 13 101 12 [1,4,0,8,0,2,11,10,0,7,6,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step265320 : Forces 13 101 13 [1,4,0,8,0,2,0,10,11,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265321 : Forces 13 101 13 [1,4,12,8,0,2,0,10,11,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step433408 : Forces 13 101 16 [1,4,0,8,12,2,0,10,11,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step433409 : Forces 13 101 16 [1,4,15,8,12,2,0,10,11,7,6,3] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step433410 : Forces 13 101 16 [1,4,0,8,12,2,15,10,11,7,6,3] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step406960 : Forces 13 101 15 [1,4,0,8,12,2,0,10,11,7,6,3] [] Required := by
  refine splitGap ?_ step433408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355211 : Forces 13 101 14 [1,4,0,8,12,2,0,10,11,7,6,3] [] Required := by
  refine advance 4 6 ?_ step406960
  decide +kernel

theorem step265322 : Forces 13 101 13 [1,4,0,8,12,2,0,10,11,7,6,3] [] Required := by
  refine advance 9 11 ?_ step355211
  decide +kernel

theorem step265323 : Forces 13 101 13 [1,4,0,8,0,2,12,10,11,7,6,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step177366 : Forces 13 101 12 [1,4,0,8,0,2,0,10,11,7,6,3] [] Required := by
  refine splitGap ?_ step265320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265321⟩, True.intro⟩, step265322⟩, True.intro⟩, step265323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110367 : Forces 13 101 11 [1,4,0,8,0,2,0,10,0,7,6,3] [] Required := by
  refine splitGap ?_ step177362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177363⟩, True.intro⟩, step177364⟩, True.intro⟩, step177365⟩, True.intro⟩, step177366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110368 : Forces 13 101 11 [1,4,0,8,0,2,0,0,10,7,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x55120e61e314824418820c2),(833,p 0x113c7398314a)] ?_
  decide +kernel

theorem step58066 : Forces 13 101 10 [1,4,0,8,0,2,0,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step110363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110364⟩, True.intro⟩, step110365⟩, True.intro⟩, step110366⟩, step110367⟩, step110368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26633 : Forces 13 101 9 [1,4,0,8,0,2,0,0,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step58066
  decide +kernel

theorem step177367 : Forces 13 101 12 [1,4,0,0,8,2,0,0,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step177368 : Forces 13 101 12 [1,4,11,0,8,2,0,0,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step177369 : Forces 13 101 12 [1,4,0,11,8,2,0,0,0,7,6,3] [] Required := by
  refine priced 4 [(1,p 0x2a89e39cc1c318818c2),(1,p 0x4d13c739818c6),(1,p 0x264210)] ?_
  decide +kernel

theorem step177370 : Forces 13 101 12 [1,4,0,0,8,2,11,0,0,7,6,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step265324 : Forces 13 101 13 [1,4,0,0,8,2,0,11,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step265325 : Forces 13 101 13 [1,4,12,0,8,2,0,11,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step265326 : Forces 13 101 13 [1,4,0,12,8,2,0,11,0,7,6,3] [] Required := by
  refine priced 4 [(1,p 0x29291e39cc1c318818c2),(1,p 0x4a523c739818c6),(1,p 0x4a52)] ?_
  decide +kernel

theorem step265327 : Forces 13 101 13 [1,4,0,0,8,2,12,11,0,7,6,3] [] Required := by
  refine priced 2 [(1,p 0x25291618c6),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step265328 : Forces 13 101 13 [1,4,0,0,8,2,0,11,12,7,6,3] [] Required := by
  refine priced 10001 [(1429,p 0x1120e60e728d24318818c2),(1428,p 0x78e730d1c318818c2)] ?_
  decide +kernel

theorem step177371 : Forces 13 101 12 [1,4,0,0,8,2,0,11,0,7,6,3] [] Required := by
  refine splitGap ?_ step265324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265325⟩, step265326⟩, True.intro⟩, True.intro⟩, step265327⟩, True.intro⟩, step265328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177372 : Forces 13 101 12 [1,4,0,0,8,2,0,0,11,7,6,3] [] Required := by
  refine priced 3 [(1,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step110369 : Forces 13 101 11 [1,4,0,0,8,2,0,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step177367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177368⟩, step177369⟩, True.intro⟩, True.intro⟩, step177370⟩, step177371⟩, step177372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58067 : Forces 13 101 10 [1,4,0,0,8,2,0,0,0,7,6,3] [] Required := by
  refine advance 4 6 ?_ step110369
  decide +kernel

theorem step26634 : Forces 13 101 9 [1,4,0,0,8,2,0,0,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step58067
  decide +kernel

theorem step177373 : Forces 13 101 12 [1,4,0,0,0,2,8,0,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step177374 : Forces 13 101 12 [1,4,11,0,0,2,8,0,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step265329 : Forces 13 101 13 [1,4,0,11,0,2,8,0,0,7,6,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step265330 : Forces 13 101 13 [1,4,12,11,0,2,8,0,0,7,6,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step265331 : Forces 13 101 13 [1,4,0,11,12,2,8,0,0,7,6,3] [] Required := by
  refine priced 4 [(1,p 0x174c841c420c24318818c2)] ?_
  decide +kernel

theorem step265332 : Forces 13 101 13 [1,4,0,11,0,2,8,12,0,7,6,3] [] Required := by
  refine priced 4 [(1,p 0xa4a4314a1c318818c2),(1,p 0x12948629418c6),(1,p 0x4a52)] ?_
  decide +kernel

theorem step406961 : Forces 13 101 15 [1,4,0,11,0,2,8,0,12,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step406962 : Forces 13 101 15 [1,4,14,11,0,2,8,0,12,7,6,3] [] Required := by
  refine collision 2 4 8 11 25 ?_
  decide +kernel

theorem step406963 : Forces 13 101 15 [1,4,0,11,14,2,8,0,12,7,6,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step433411 : Forces 13 101 16 [1,4,0,11,0,2,8,14,12,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step433412 : Forces 13 101 16 [1,4,15,11,0,2,8,14,12,7,6,3] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step433413 : Forces 13 101 16 [1,4,0,11,15,2,8,14,12,7,6,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step406964 : Forces 13 101 15 [1,4,0,11,0,2,8,14,12,7,6,3] [] Required := by
  refine splitGap ?_ step433411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433412⟩, True.intro⟩, step433413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355212 : Forces 13 101 14 [1,4,0,11,0,2,8,0,12,7,6,3] [] Required := by
  refine splitGap ?_ step406961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406962⟩, True.intro⟩, step406963⟩, True.intro⟩, True.intro⟩, step406964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265333 : Forces 13 101 13 [1,4,0,11,0,2,8,0,12,7,6,3] [] Required := by
  refine advance 9 11 ?_ step355212
  decide +kernel

theorem step177375 : Forces 13 101 12 [1,4,0,11,0,2,8,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step265329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265330⟩, True.intro⟩, step265331⟩, True.intro⟩, True.intro⟩, step265332⟩, step265333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177376 : Forces 13 101 12 [1,4,0,0,11,2,8,0,0,7,6,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step177377 : Forces 13 101 12 [1,4,0,0,0,2,8,11,0,7,6,3] [] Required := by
  refine priced 9999 [(256,p 0xc98940a49c524c44f24418820c2),(2821,p 0x52523491c318818c2),(1282,p 0x25291a2108)] ?_
  decide +kernel

theorem step177378 : Forces 13 101 12 [1,4,0,0,0,2,8,0,11,7,6,3] [] Required := by
  refine priced 4 [(1,p 0x4c841c420c3cb24318818c2)] ?_
  decide +kernel

theorem step110370 : Forces 13 101 11 [1,4,0,0,0,2,8,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step177373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177374⟩, step177375⟩, step177376⟩, True.intro⟩, True.intro⟩, step177377⟩, step177378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58068 : Forces 13 101 10 [1,4,0,0,0,2,8,0,0,7,6,3] [] Required := by
  refine advance 5 7 ?_ step110370
  decide +kernel

theorem step26635 : Forces 13 101 9 [1,4,0,0,0,2,8,0,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step58068
  decide +kernel

theorem step110371 : Forces 13 101 11 [1,4,0,0,0,2,0,8,0,7,6,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step110372 : Forces 13 101 11 [1,4,10,0,0,2,0,8,0,7,6,3] [] Required := by
  refine priced 9999 [(769,p 0xc96941120e61e68841842082102),(769,p 0x2a4a503c73986922106),(1539,p 0x4a523c73986922106),(769,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step177379 : Forces 13 101 12 [1,4,0,10,0,2,0,8,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177380 : Forces 13 101 12 [1,4,11,10,0,2,0,8,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step177381 : Forces 13 101 12 [1,4,0,10,11,2,0,8,0,7,6,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step177382 : Forces 13 101 12 [1,4,0,10,0,2,11,8,0,7,6,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step177383 : Forces 13 101 12 [1,4,0,10,0,2,0,8,11,7,6,3] [] Required := by
  refine priced 10 [(1,p 0x1120e61e314824418820c2),(1,p 0x1120e61e314824318818c2)] ?_
  decide +kernel

theorem step110373 : Forces 13 101 11 [1,4,0,10,0,2,0,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step177379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177380⟩, True.intro⟩, step177381⟩, True.intro⟩, step177382⟩, True.intro⟩, step177383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177384 : Forces 13 101 12 [1,4,0,0,10,2,0,8,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step177385 : Forces 13 101 12 [1,4,11,0,10,2,0,8,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step406965 : Forces 13 101 15 [1,4,0,11,10,2,0,8,0,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step433414 : Forces 13 101 16 [1,4,14,11,10,2,0,8,0,7,6,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step433415 : Forces 13 101 16 [1,4,14,11,10,2,15,8,0,7,6,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step433416 : Forces 13 101 16 [1,4,14,11,10,2,0,8,15,7,6,3] [] Required := by
  refine collision 1 5 7 12 39 ?_
  decide +kernel

theorem step406966 : Forces 13 101 15 [1,4,14,11,10,2,0,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step433414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433415⟩, True.intro⟩, step433416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406967 : Forces 13 101 15 [1,4,0,11,10,2,14,8,0,7,6,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step406968 : Forces 13 101 15 [1,4,0,11,10,2,0,8,14,7,6,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step355213 : Forces 13 101 14 [1,4,0,11,10,2,0,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step406965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406967⟩, True.intro⟩, step406968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265334 : Forces 13 101 13 [1,4,0,11,10,2,0,8,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step355213
  decide +kernel

theorem step177386 : Forces 13 101 12 [1,4,0,11,10,2,0,8,0,7,6,3] [] Required := by
  refine advance 4 6 ?_ step265334
  decide +kernel

theorem step177387 : Forces 13 101 12 [1,4,0,0,10,2,11,8,0,7,6,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step177388 : Forces 13 101 12 [1,4,0,0,10,2,0,8,11,7,6,3] [] Required := by
  refine priced 10 [(1,p 0x1120e60e728d24418820c2),(1,p 0x1120e60e728d24318818c2)] ?_
  decide +kernel

theorem step110374 : Forces 13 101 11 [1,4,0,0,10,2,0,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step177384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177385⟩, step177386⟩, True.intro⟩, True.intro⟩, step177387⟩, True.intro⟩, step177388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177389 : Forces 13 101 12 [1,4,0,0,0,2,10,8,0,7,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step177390 : Forces 13 101 12 [1,4,11,0,0,2,10,8,0,7,6,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step406969 : Forces 13 101 15 [1,4,0,11,0,2,10,8,0,7,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step406970 : Forces 13 101 15 [1,4,14,11,0,2,10,8,0,7,6,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step406971 : Forces 13 101 15 [1,4,0,11,14,2,10,8,0,7,6,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step406972 : Forces 13 101 15 [1,4,0,11,0,2,10,8,14,7,6,3] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step355214 : Forces 13 101 14 [1,4,0,11,0,2,10,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step406969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406970⟩, True.intro⟩, step406971⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265335 : Forces 13 101 13 [1,4,0,11,0,2,10,8,0,7,6,3] [] Required := by
  refine advance 9 11 ?_ step355214
  decide +kernel

theorem step177391 : Forces 13 101 12 [1,4,0,11,0,2,10,8,0,7,6,3] [] Required := by
  refine advance 5 7 ?_ step265335
  decide +kernel

theorem step177392 : Forces 13 101 12 [1,4,0,0,11,2,10,8,0,7,6,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step177393 : Forces 13 101 12 [1,4,0,0,0,2,10,8,11,7,6,3] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110375 : Forces 13 101 11 [1,4,0,0,0,2,10,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step177389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177390⟩, step177391⟩, step177392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110376 : Forces 13 101 11 [1,4,0,0,0,2,0,8,10,7,6,3] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step58069 : Forces 13 101 10 [1,4,0,0,0,2,0,8,0,7,6,3] [] Required := by
  refine splitGap ?_ step110371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110372⟩, step110373⟩, step110374⟩, True.intro⟩, step110375⟩, True.intro⟩, step110376⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26636 : Forces 13 101 9 [1,4,0,0,0,2,0,8,0,7,6,3] [] Required := by
  refine advance 10 12 ?_ step58069
  decide +kernel

theorem step26637 : Forces 13 101 9 [1,4,0,0,0,2,0,0,8,7,6,3] [] Required := by
  refine priced 9999 [(682,p 0xaa641cc3cd24418820c2),(227,p 0xaa241cc3cd24418820c2),(682,p 0xaa241cc3cd24318818c2),(227,p 0xaa239cc3cd24318818c2),(227,p 0x99e39cc34d24318818c2)] ?_
  decide +kernel

theorem step12065 : Forces 13 101 8 [1,4,0,0,0,2,0,0,0,7,6,3] [] Required := by
  refine splitGap ?_ step26631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26632⟩, step26633⟩, step26634⟩, True.intro⟩, step26635⟩, step26636⟩, step26637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
