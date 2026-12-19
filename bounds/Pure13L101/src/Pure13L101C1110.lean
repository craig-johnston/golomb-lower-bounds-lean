import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35290 : Forces 13 101 9 [1,0,0,3,0,5,7,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step135023 : Forces 13 101 11 [1,8,0,3,0,5,7,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step135024 : Forces 13 101 11 [1,8,10,3,0,5,7,0,0,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x6594c941c420c3c72902946),(1,p 0x32ca64a0e21061e3148),(2,p 0x32aa6420e21061a3148),(2,p 0x264210)] ?_
  decide +kernel

theorem step135025 : Forces 13 101 11 [1,8,0,3,10,5,7,0,0,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x19659250712830841442083c618830c2),(1,p 0x6594c841c420c2c418820c2),(5,p 0xaa64210)] ?_
  decide +kernel

theorem step211353 : Forces 13 101 12 [1,8,0,3,0,5,7,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211354 : Forces 13 101 12 [1,8,11,3,0,5,7,10,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step211355 : Forces 13 101 12 [1,8,0,3,11,5,7,10,0,0,4,2] [] Required := by
  refine priced 9999 [(357,p 0xcb2625031271893094944a4844718838c2),(357,p 0x32c94940949c4a4c34418820c2),(715,p 0x6494a420c6)] ?_
  decide +kernel

theorem step377311 : Forces 13 101 14 [1,8,0,3,0,5,7,10,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377312 : Forces 13 101 14 [1,8,13,3,0,5,7,10,11,0,4,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step377313 : Forces 13 101 14 [1,8,0,3,13,5,7,10,11,0,4,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step377314 : Forces 13 101 14 [1,8,0,3,0,5,7,10,11,13,4,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step303907 : Forces 13 101 13 [1,8,0,3,0,5,7,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step377311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377312⟩, True.intro⟩, step377313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211356 : Forces 13 101 12 [1,8,0,3,0,5,7,10,11,0,4,2] [] Required := by
  refine advance 5 7 ?_ step303907
  decide +kernel

theorem step211357 : Forces 13 101 12 [1,8,0,3,0,5,7,10,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step135026 : Forces 13 101 11 [1,8,0,3,0,5,7,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step211353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211354⟩, True.intro⟩, step211355⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211356⟩, step211357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211358 : Forces 13 101 12 [1,8,0,3,0,5,7,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step211359 : Forces 13 101 12 [1,8,11,3,0,5,7,0,10,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c3c72902946),(834,p 0x193149264a0e21061e3148),(833,p 0x4210)] ?_
  decide +kernel

theorem step211360 : Forces 13 101 12 [1,8,0,3,11,5,7,0,10,0,4,2] [] Required := by
  refine priced 4998 [(128,p 0xc98a49931071883094144a083c718838c2),(513,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step377315 : Forces 13 101 14 [1,8,0,3,0,5,7,11,10,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377316 : Forces 13 101 14 [1,8,13,3,0,5,7,11,10,0,4,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step377317 : Forces 13 101 14 [1,8,0,3,13,5,7,11,10,0,4,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step377318 : Forces 13 101 14 [1,8,0,3,0,5,7,11,10,13,4,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step303908 : Forces 13 101 13 [1,8,0,3,0,5,7,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step377315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377316⟩, True.intro⟩, step377317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211361 : Forces 13 101 12 [1,8,0,3,0,5,7,11,10,0,4,2] [] Required := by
  refine advance 5 7 ?_ step303908
  decide +kernel

theorem step377319 : Forces 13 101 14 [1,8,0,3,0,5,7,0,10,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step377320 : Forces 13 101 14 [1,8,13,3,0,5,7,0,10,11,4,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step377321 : Forces 13 101 14 [1,8,0,3,13,5,7,0,10,11,4,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step377322 : Forces 13 101 14 [1,8,0,3,0,5,7,13,10,11,4,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step303909 : Forces 13 101 13 [1,8,0,3,0,5,7,0,10,11,4,2] [] Required := by
  refine splitGap ?_ step377319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377320⟩, True.intro⟩, step377321⟩, True.intro⟩, True.intro⟩, step377322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211362 : Forces 13 101 12 [1,8,0,3,0,5,7,0,10,11,4,2] [] Required := by
  refine advance 5 7 ?_ step303909
  decide +kernel

theorem step135027 : Forces 13 101 11 [1,8,0,3,0,5,7,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step211358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211359⟩, True.intro⟩, step211360⟩, True.intro⟩, True.intro⟩, step211361⟩, True.intro⟩, step211362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211363 : Forces 13 101 12 [1,8,0,3,0,5,7,0,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step211364 : Forces 13 101 12 [1,8,11,3,0,5,7,0,0,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step211365 : Forces 13 101 12 [1,8,0,3,11,5,7,0,0,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step377323 : Forces 13 101 14 [1,8,0,3,0,5,7,11,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377324 : Forces 13 101 14 [1,8,13,3,0,5,7,11,0,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step377325 : Forces 13 101 14 [1,8,0,3,13,5,7,11,0,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step377326 : Forces 13 101 14 [1,8,0,3,0,5,7,11,13,10,4,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step303910 : Forces 13 101 13 [1,8,0,3,0,5,7,11,0,10,4,2] [] Required := by
  refine splitGap ?_ step377323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377324⟩, True.intro⟩, step377325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211366 : Forces 13 101 12 [1,8,0,3,0,5,7,11,0,10,4,2] [] Required := by
  refine advance 5 7 ?_ step303910
  decide +kernel

theorem step377327 : Forces 13 101 14 [1,8,0,3,0,5,7,0,11,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step377328 : Forces 13 101 14 [1,8,13,3,0,5,7,0,11,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step377329 : Forces 13 101 14 [1,8,0,3,13,5,7,0,11,10,4,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step377330 : Forces 13 101 14 [1,8,0,3,0,5,7,13,11,10,4,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step303911 : Forces 13 101 13 [1,8,0,3,0,5,7,0,11,10,4,2] [] Required := by
  refine splitGap ?_ step377327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377328⟩, True.intro⟩, step377329⟩, True.intro⟩, True.intro⟩, step377330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211367 : Forces 13 101 12 [1,8,0,3,0,5,7,0,11,10,4,2] [] Required := by
  refine advance 5 7 ?_ step303911
  decide +kernel

theorem step135028 : Forces 13 101 11 [1,8,0,3,0,5,7,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step211363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211364⟩, True.intro⟩, step211365⟩, True.intro⟩, True.intro⟩, step211366⟩, step211367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75159 : Forces 13 101 10 [1,8,0,3,0,5,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step135023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135024⟩, True.intro⟩, step135025⟩, True.intro⟩, True.intro⟩, step135026⟩, step135027⟩, step135028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35291 : Forces 13 101 9 [1,8,0,3,0,5,7,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step75159
  decide +kernel

theorem step75160 : Forces 13 101 10 [1,0,8,3,0,5,7,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step75161 : Forces 13 101 10 [1,9,8,3,0,5,7,0,0,0,4,2] [] Required := by
  refine priced 9999 [(222,p 0x19653250712830f1ca40c51852882942),(889,p 0x32ca64a0e21061e3148),(1111,p 0x194d321071a2948),(889,p 0x264210)] ?_
  decide +kernel

theorem step75162 : Forces 13 101 10 [1,0,8,3,9,5,7,0,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step135029 : Forces 13 101 11 [1,0,8,3,0,5,7,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step135030 : Forces 13 101 11 [1,10,8,3,0,5,7,9,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step135031 : Forces 13 101 11 [1,0,8,3,10,5,7,9,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 21 ?_
  decide +kernel

theorem step135032 : Forces 13 101 11 [1,0,8,3,0,5,7,9,10,0,4,2] [] Required := by
  refine priced 10002 [(1111,p 0x32629229481e314818a3122082),(556,p 0x1929491a294814a3122082)] ?_
  decide +kernel

theorem step135033 : Forces 13 101 11 [1,0,8,3,0,5,7,9,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step75163 : Forces 13 101 10 [1,0,8,3,0,5,7,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step135029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135030⟩, True.intro⟩, True.intro⟩, step135031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135032⟩, step135033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75164 : Forces 13 101 10 [1,0,8,3,0,5,7,0,9,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x1931492a4a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314818a3122082),(1,p 0x193149264a0e25061a294814a3122082)] ?_
  decide +kernel

theorem step75165 : Forces 13 101 10 [1,0,8,3,0,5,7,0,0,9,4,2] [] Required := by
  refine priced 10000 [(833,p 0xcaa4a0e25061e394818a3122082),(417,p 0xca6420e21061e394818a3122082),(1250,p 0x4d121070a1082)] ?_
  decide +kernel

theorem step35292 : Forces 13 101 9 [1,0,8,3,0,5,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step75160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75161⟩, True.intro⟩, True.intro⟩, step75162⟩, True.intro⟩, True.intro⟩, step75163⟩, step75164⟩, step75165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35293 : Forces 13 101 9 [1,0,0,3,8,5,7,0,0,0,4,2] [] Required := by
  refine priced 9999 [(222,p 0x32cb2520e25061082884107962882),(222,p 0x32cae4a0e25061082884106922082),(889,p 0xcb299283884184922082),(223,p 0xca6890838841848a1082)] ?_
  decide +kernel

theorem step75166 : Forces 13 101 10 [1,0,0,3,0,5,7,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step211368 : Forces 13 101 12 [1,9,0,3,0,5,7,8,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211369 : Forces 13 101 12 [1,9,11,3,0,5,7,8,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step211370 : Forces 13 101 12 [1,9,0,3,11,5,7,8,0,0,4,2] [] Required := by
  refine priced 9999 [(357,p 0xcb2625031271893094944a4844718838c2),(357,p 0x32c94940949c4a4c34418820c2),(715,p 0x6494a420c6)] ?_
  decide +kernel

theorem step377331 : Forces 13 101 14 [1,9,0,3,0,5,7,8,11,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377332 : Forces 13 101 14 [1,9,13,3,0,5,7,8,11,0,4,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step377333 : Forces 13 101 14 [1,9,0,3,13,5,7,8,11,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x326292314818a38c518528a44718838c2)] ?_
  decide +kernel

theorem step377334 : Forces 13 101 14 [1,9,0,3,0,5,7,8,11,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step303912 : Forces 13 101 13 [1,9,0,3,0,5,7,8,11,0,4,2] [] Required := by
  refine splitGap ?_ step377331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377332⟩, True.intro⟩, step377333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211371 : Forces 13 101 12 [1,9,0,3,0,5,7,8,11,0,4,2] [] Required := by
  refine advance 5 7 ?_ step303912
  decide +kernel

theorem step211372 : Forces 13 101 12 [1,9,0,3,0,5,7,8,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step135034 : Forces 13 101 11 [1,9,0,3,0,5,7,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step211368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211369⟩, True.intro⟩, step211370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211371⟩, step211372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75167 : Forces 13 101 10 [1,9,0,3,0,5,7,8,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135034
  decide +kernel

theorem step75168 : Forces 13 101 10 [1,0,9,3,0,5,7,8,0,0,4,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step75169 : Forces 13 101 10 [1,0,0,3,9,5,7,8,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step75170 : Forces 13 101 10 [1,0,0,3,0,5,7,8,9,0,4,2] [] Required := by
  refine priced 100 [(2,p 0x19314918a40c51c628c4c929089e3882),(1,p 0xc98a48c520528e4482906922082),(10,p 0x3262923c62904922082)] ?_
  decide +kernel

theorem step75171 : Forces 13 101 10 [1,0,0,3,0,5,7,8,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step35294 : Forces 13 101 9 [1,0,0,3,0,5,7,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step75166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75167⟩, step75168⟩, True.intro⟩, step75169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75170⟩, step75171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35295 : Forces 13 101 9 [1,0,0,3,0,5,7,0,8,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x32629254941c4a0c3c72906922082),(1,p 0x32629254941c4a0c3c72904922082),(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step35296 : Forces 13 101 9 [1,0,0,3,0,5,7,0,0,8,4,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step15796 : Forces 13 101 8 [1,0,0,3,0,5,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35291⟩, step35292⟩, True.intro⟩, step35293⟩, True.intro⟩, True.intro⟩, step35294⟩, step35295⟩, step35296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35297 : Forces 13 101 9 [1,0,0,3,0,5,0,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step135035 : Forces 13 101 11 [1,8,0,3,0,5,0,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step135036 : Forces 13 101 11 [1,8,10,3,0,5,0,7,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step135037 : Forces 13 101 11 [1,8,0,3,10,5,0,7,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0992730839441c834518828c2)] ?_
  decide +kernel

theorem step211373 : Forces 13 101 12 [1,8,0,3,0,5,10,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211374 : Forces 13 101 12 [1,8,11,3,0,5,10,7,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step211375 : Forces 13 101 12 [1,8,0,3,11,5,10,7,0,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x32c98940949c4a4c34518828c2),(834,p 0x194c94a020c6)] ?_
  decide +kernel

theorem step303913 : Forces 13 101 13 [1,8,0,3,0,5,10,7,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303914 : Forces 13 101 13 [1,8,12,3,0,5,10,7,11,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step303915 : Forces 13 101 13 [1,8,0,3,12,5,10,7,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step303916 : Forces 13 101 13 [1,8,0,3,0,5,10,7,11,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step211376 : Forces 13 101 12 [1,8,0,3,0,5,10,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step303913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303914⟩, True.intro⟩, step303915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211377 : Forces 13 101 12 [1,8,0,3,0,5,10,7,0,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step135038 : Forces 13 101 11 [1,8,0,3,0,5,10,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step211373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211374⟩, True.intro⟩, step211375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211376⟩, step211377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211378 : Forces 13 101 12 [1,8,0,3,0,5,0,7,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303917 : Forces 13 101 13 [1,8,11,3,0,5,0,7,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step303918 : Forces 13 101 13 [1,8,11,3,12,5,0,7,10,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step303919 : Forces 13 101 13 [1,8,11,3,0,5,12,7,10,0,4,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step303920 : Forces 13 101 13 [1,8,11,3,0,5,0,7,10,12,4,2] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step211379 : Forces 13 101 12 [1,8,11,3,0,5,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step303917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303918⟩, True.intro⟩, step303919⟩, True.intro⟩, True.intro⟩, step303920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211380 : Forces 13 101 12 [1,8,0,3,11,5,0,7,10,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520992730839441c834518828c2)] ?_
  decide +kernel

theorem step303921 : Forces 13 101 13 [1,8,0,3,0,5,11,7,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303922 : Forces 13 101 13 [1,8,12,3,0,5,11,7,10,0,4,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step303923 : Forces 13 101 13 [1,8,0,3,12,5,11,7,10,0,4,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step303924 : Forces 13 101 13 [1,8,0,3,0,5,11,7,10,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step211381 : Forces 13 101 12 [1,8,0,3,0,5,11,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step303921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303922⟩, True.intro⟩, step303923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211382 : Forces 13 101 12 [1,8,0,3,0,5,0,7,10,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step135039 : Forces 13 101 11 [1,8,0,3,0,5,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step211378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211379⟩, True.intro⟩, step211380⟩, True.intro⟩, step211381⟩, True.intro⟩, True.intro⟩, step211382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211383 : Forces 13 101 12 [1,8,0,3,0,5,0,7,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211384 : Forces 13 101 12 [1,8,11,3,0,5,0,7,0,10,4,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step211385 : Forces 13 101 12 [1,8,0,3,11,5,0,7,0,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step211386 : Forces 13 101 12 [1,8,0,3,0,5,11,7,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step303925 : Forces 13 101 13 [1,8,0,3,0,5,0,7,11,10,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303926 : Forces 13 101 13 [1,8,12,3,0,5,0,7,11,10,4,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step377335 : Forces 13 101 14 [1,8,0,3,12,5,0,7,11,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step377336 : Forces 13 101 14 [1,8,13,3,12,5,0,7,11,10,4,2] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step377337 : Forces 13 101 14 [1,8,0,3,12,5,13,7,11,10,4,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step303927 : Forces 13 101 13 [1,8,0,3,12,5,0,7,11,10,4,2] [] Required := by
  refine splitGap ?_ step377335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303928 : Forces 13 101 13 [1,8,0,3,0,5,12,7,11,10,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step211387 : Forces 13 101 12 [1,8,0,3,0,5,0,7,11,10,4,2] [] Required := by
  refine splitGap ?_ step303925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303926⟩, True.intro⟩, step303927⟩, True.intro⟩, step303928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135040 : Forces 13 101 11 [1,8,0,3,0,5,0,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step211383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211384⟩, True.intro⟩, step211385⟩, True.intro⟩, step211386⟩, True.intro⟩, step211387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75172 : Forces 13 101 10 [1,8,0,3,0,5,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step135035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135036⟩, True.intro⟩, step135037⟩, True.intro⟩, step135038⟩, True.intro⟩, step135039⟩, step135040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35298 : Forces 13 101 9 [1,8,0,3,0,5,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step75172
  decide +kernel

theorem step75173 : Forces 13 101 10 [1,0,8,3,0,5,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step75174 : Forces 13 101 10 [1,9,8,3,0,5,0,7,0,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x3299294111ce61a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step75175 : Forces 13 101 10 [1,0,8,3,9,5,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step135041 : Forces 13 101 11 [1,0,8,3,0,5,9,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step135042 : Forces 13 101 11 [1,10,8,3,0,5,9,7,0,0,4,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step135043 : Forces 13 101 11 [1,0,8,3,10,5,9,7,0,0,4,2] [] Required := by
  refine collision 2 5 5 8 21 ?_
  decide +kernel

theorem step135044 : Forces 13 101 11 [1,0,8,3,0,5,9,7,10,0,4,2] [] Required := by
  refine priced 10002 [(1111,p 0x32629229481e314818a3122082),(556,p 0x1929491a294814a3122082)] ?_
  decide +kernel

theorem step135045 : Forces 13 101 11 [1,0,8,3,0,5,9,7,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step75176 : Forces 13 101 10 [1,0,8,3,0,5,9,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step135041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135042⟩, True.intro⟩, True.intro⟩, step135043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135044⟩, step135045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75177 : Forces 13 101 10 [1,0,8,3,0,5,0,7,9,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step135046 : Forces 13 101 11 [1,0,8,3,0,5,0,7,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step135047 : Forces 13 101 11 [1,10,8,3,0,5,0,7,0,9,4,2] [] Required := by
  refine collision 0 2 2 4 11 ?_
  decide +kernel

theorem step135048 : Forces 13 101 11 [1,0,8,3,10,5,0,7,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step135049 : Forces 13 101 11 [1,0,8,3,0,5,10,7,0,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step135050 : Forces 13 101 11 [1,0,8,3,0,5,0,7,10,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step75178 : Forces 13 101 10 [1,0,8,3,0,5,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step135046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135047⟩, True.intro⟩, True.intro⟩, step135048⟩, True.intro⟩, step135049⟩, True.intro⟩, step135050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35299 : Forces 13 101 9 [1,0,8,3,0,5,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step75173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75174⟩, True.intro⟩, True.intro⟩, step75175⟩, True.intro⟩, step75176⟩, True.intro⟩, step75177⟩, step75178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35300 : Forces 13 101 9 [1,0,0,3,8,5,0,7,0,0,4,2] [] Required := by
  refine priced 10004 [(192,p 0x32c98941524e610728839069a3082),(577,p 0x32c98941524e61072883906962882),(193,p 0x32c96941120e61072883906962882)] ?_
  decide +kernel

theorem step75179 : Forces 13 101 10 [1,0,0,3,0,5,8,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step211388 : Forces 13 101 12 [1,9,0,3,0,5,8,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step211389 : Forces 13 101 12 [1,9,11,3,0,5,8,7,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step211390 : Forces 13 101 12 [1,9,0,3,11,5,8,7,0,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x32c98940949c4a4c34518828c2),(834,p 0x194c94a020c6)] ?_
  decide +kernel

theorem step303929 : Forces 13 101 13 [1,9,0,3,0,5,8,7,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303930 : Forces 13 101 13 [1,9,12,3,0,5,8,7,11,0,4,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step303931 : Forces 13 101 13 [1,9,0,3,12,5,8,7,11,0,4,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step303932 : Forces 13 101 13 [1,9,0,3,0,5,8,7,11,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step211391 : Forces 13 101 12 [1,9,0,3,0,5,8,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step303929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303930⟩, True.intro⟩, step303931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211392 : Forces 13 101 12 [1,9,0,3,0,5,8,7,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step135051 : Forces 13 101 11 [1,9,0,3,0,5,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step211388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211389⟩, True.intro⟩, step211390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211391⟩, step211392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75180 : Forces 13 101 10 [1,9,0,3,0,5,8,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135051
  decide +kernel

theorem step135052 : Forces 13 101 11 [1,0,9,3,0,5,8,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step135053 : Forces 13 101 11 [1,10,9,3,0,5,8,7,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step135054 : Forces 13 101 11 [1,0,9,3,10,5,8,7,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step135055 : Forces 13 101 11 [1,0,9,3,0,5,8,7,10,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x3262922d481e394818a3122082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step211393 : Forces 13 101 12 [1,0,9,3,0,5,8,7,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step211394 : Forces 13 101 12 [1,11,9,3,0,5,8,7,0,10,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step211395 : Forces 13 101 12 [1,0,9,3,11,5,8,7,0,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step211396 : Forces 13 101 12 [1,0,9,3,0,5,8,7,11,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step135056 : Forces 13 101 11 [1,0,9,3,0,5,8,7,0,10,4,2] [] Required := by
  refine splitGap ?_ step211393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step211394⟩, True.intro⟩, True.intro⟩, step211395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75181 : Forces 13 101 10 [1,0,9,3,0,5,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step135052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135053⟩, True.intro⟩, True.intro⟩, step135054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135055⟩, step135056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75182 : Forces 13 101 10 [1,0,0,3,9,5,8,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65931281293894985962882),(1,p 0x32c92940949c4922082),(1,p 0x194c94a038e1882)] ?_
  decide +kernel

theorem step75183 : Forces 13 101 10 [1,0,0,3,0,5,8,7,9,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x64c52452903c72905922082)] ?_
  decide +kernel

theorem step75184 : Forces 13 101 10 [1,0,0,3,0,5,8,7,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step35301 : Forces 13 101 9 [1,0,0,3,0,5,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step75179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75180⟩, step75181⟩, True.intro⟩, step75182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75183⟩, step75184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75185 : Forces 13 101 10 [1,0,0,3,0,5,0,7,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step211397 : Forces 13 101 12 [1,9,0,3,0,5,0,7,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303933 : Forces 13 101 13 [1,9,11,3,0,5,0,7,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step303934 : Forces 13 101 13 [1,9,11,3,12,5,0,7,8,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step303935 : Forces 13 101 13 [1,9,11,3,0,5,12,7,8,0,4,2] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step303936 : Forces 13 101 13 [1,9,11,3,0,5,0,7,8,12,4,2] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step211398 : Forces 13 101 12 [1,9,11,3,0,5,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step303933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303934⟩, True.intro⟩, step303935⟩, True.intro⟩, True.intro⟩, step303936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211399 : Forces 13 101 12 [1,9,0,3,11,5,0,7,8,0,4,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520c96730939449c834618830c2),(1,p 0xc98a48c520992730839439c834518828c2),(2,p 0xc98a48c520992730739439c834518828c2),(1,p 0xc98a48c520992730739439c834418820c2)] ?_
  decide +kernel

theorem step303937 : Forces 13 101 13 [1,9,0,3,0,5,11,7,8,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303938 : Forces 13 101 13 [1,9,12,3,0,5,11,7,8,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step303939 : Forces 13 101 13 [1,9,0,3,12,5,11,7,8,0,4,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step303940 : Forces 13 101 13 [1,9,0,3,0,5,11,7,8,12,4,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step211400 : Forces 13 101 12 [1,9,0,3,0,5,11,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step303937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303938⟩, True.intro⟩, step303939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211401 : Forces 13 101 12 [1,9,0,3,0,5,0,7,8,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step135057 : Forces 13 101 11 [1,9,0,3,0,5,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step211397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211398⟩, True.intro⟩, step211399⟩, True.intro⟩, step211400⟩, True.intro⟩, True.intro⟩, step211401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75186 : Forces 13 101 10 [1,9,0,3,0,5,0,7,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step135057
  decide +kernel

theorem step75187 : Forces 13 101 10 [1,0,9,3,0,5,0,7,8,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step75188 : Forces 13 101 10 [1,0,0,3,9,5,0,7,8,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step75189 : Forces 13 101 10 [1,0,0,3,0,5,9,7,8,0,4,2] [] Required := by
  refine priced 9999 [(345,p 0x19314918a40c51c628c4c929079a3082),(689,p 0x64c52452903c62905922082),(690,p 0x38a1082)] ?_
  decide +kernel

theorem step75190 : Forces 13 101 10 [1,0,0,3,0,5,0,7,8,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step35302 : Forces 13 101 9 [1,0,0,3,0,5,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step75185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75186⟩, step75187⟩, True.intro⟩, step75188⟩, True.intro⟩, step75189⟩, True.intro⟩, True.intro⟩, step75190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75191 : Forces 13 101 10 [1,0,0,3,0,5,0,7,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step211402 : Forces 13 101 12 [1,9,0,3,0,5,0,7,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211403 : Forces 13 101 12 [1,9,11,3,0,5,0,7,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step211404 : Forces 13 101 12 [1,9,0,3,11,5,0,7,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step377338 : Forces 13 101 14 [1,9,0,3,0,5,11,7,0,8,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step377339 : Forces 13 101 14 [1,9,13,3,0,5,11,7,0,8,4,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step377340 : Forces 13 101 14 [1,9,0,3,13,5,11,7,0,8,4,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step377341 : Forces 13 101 14 [1,9,0,3,0,5,11,7,13,8,4,2] [] Required := by
  refine priced 10000 [(345,p 0x2641483c518828c2),(1034,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step303941 : Forces 13 101 13 [1,9,0,3,0,5,11,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step377338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377339⟩, True.intro⟩, step377340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377341⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211405 : Forces 13 101 12 [1,9,0,3,0,5,11,7,0,8,4,2] [] Required := by
  refine advance 9 11 ?_ step303941
  decide +kernel

theorem step211406 : Forces 13 101 12 [1,9,0,3,0,5,0,7,11,8,4,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step135058 : Forces 13 101 11 [1,9,0,3,0,5,0,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step211402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211403⟩, True.intro⟩, step211404⟩, True.intro⟩, step211405⟩, True.intro⟩, step211406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75192 : Forces 13 101 10 [1,9,0,3,0,5,0,7,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step135058
  decide +kernel

theorem step75193 : Forces 13 101 10 [1,0,9,3,0,5,0,7,0,8,4,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step75194 : Forces 13 101 10 [1,0,0,3,9,5,0,7,0,8,4,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step75195 : Forces 13 101 10 [1,0,0,3,0,5,9,7,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step75196 : Forces 13 101 10 [1,0,0,3,0,5,0,7,9,8,4,2] [] Required := by
  refine priced 10002 [(471,p 0x2e49cc4482906962882),(117,p 0x2641cc3c72905962082),(118,p 0x2641cc3c72905922082),(118,p 0x2641cc3c62904922082),(117,p 0x2241cc3c62904922082),(353,p 0x2241cc3462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step35303 : Forces 13 101 9 [1,0,0,3,0,5,0,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step75191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step75192⟩, step75193⟩, True.intro⟩, step75194⟩, True.intro⟩, step75195⟩, True.intro⟩, step75196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15797 : Forces 13 101 8 [1,0,0,3,0,5,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step35297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step35298⟩, step35299⟩, True.intro⟩, step35300⟩, True.intro⟩, step35301⟩, True.intro⟩, step35302⟩, step35303⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
