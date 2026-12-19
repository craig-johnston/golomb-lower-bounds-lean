import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23257 : Forces 13 101 9 [1,2,0,0,5,0,6,0,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step23258 : Forces 13 101 9 [1,2,8,0,5,0,6,0,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step51954 : Forces 13 101 10 [1,2,0,8,5,0,6,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step51955 : Forces 13 101 10 [1,2,9,8,5,0,6,0,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51956 : Forces 13 101 10 [1,2,0,8,5,9,6,0,0,0,7,4] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step51957 : Forces 13 101 10 [1,2,0,8,5,0,6,9,0,0,7,4] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step102942 : Forces 13 101 11 [1,2,0,8,5,0,6,0,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step102943 : Forces 13 101 11 [1,2,10,8,5,0,6,0,9,0,7,4] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step102944 : Forces 13 101 11 [1,2,0,8,5,10,6,0,9,0,7,4] [] Required := by
  refine priced 9997 [(476,p 0xc98a4992d07128309414420834618830c2),(476,p 0x64c524a928388418420a2c518828c2),(1429,p 0x5294)] ?_
  decide +kernel

theorem step102945 : Forces 13 101 11 [1,2,0,8,5,0,6,10,9,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step256382 : Forces 13 101 13 [1,2,0,8,5,0,6,0,9,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256383 : Forces 13 101 13 [1,2,12,8,5,0,6,0,9,10,7,4] [] Required := by
  refine priced 18 [(1,p 0x324a0e4c83143988),(1,p 0x264a0e4473143188),(1,p 0x1321071e318a)] ?_
  decide +kernel

theorem step256384 : Forces 13 101 13 [1,2,0,8,5,12,6,0,9,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step256385 : Forces 13 101 13 [1,2,0,8,5,0,6,12,9,10,7,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step168915 : Forces 13 101 12 [1,2,0,8,5,0,6,0,9,10,7,4] [] Required := by
  refine splitGap ?_ step256382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256383⟩, True.intro⟩, True.intro⟩, step256384⟩, True.intro⟩, step256385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102946 : Forces 13 101 11 [1,2,0,8,5,0,6,0,9,10,7,4] [] Required := by
  refine advance 10 12 ?_ step168915
  decide +kernel

theorem step51958 : Forces 13 101 10 [1,2,0,8,5,0,6,0,9,0,7,4] [] Required := by
  refine splitGap ?_ step102942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102943⟩, True.intro⟩, True.intro⟩, step102944⟩, True.intro⟩, step102945⟩, True.intro⟩, step102946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102947 : Forces 13 101 11 [1,2,0,8,5,0,6,0,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step102948 : Forces 13 101 11 [1,2,10,8,5,0,6,0,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step102949 : Forces 13 101 11 [1,2,0,8,5,10,6,0,0,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step102950 : Forces 13 101 11 [1,2,0,8,5,0,6,10,0,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step256386 : Forces 13 101 13 [1,2,0,8,5,0,6,0,10,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256387 : Forces 13 101 13 [1,2,12,8,5,0,6,0,10,9,7,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step404529 : Forces 13 101 15 [1,2,0,8,5,12,6,0,10,9,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step404530 : Forces 13 101 15 [1,2,14,8,5,12,6,0,10,9,7,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step404531 : Forces 13 101 15 [1,2,0,8,5,12,6,14,10,9,7,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step350332 : Forces 13 101 14 [1,2,0,8,5,12,6,0,10,9,7,4] [] Required := by
  refine splitGap ?_ step404529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256388 : Forces 13 101 13 [1,2,0,8,5,12,6,0,10,9,7,4] [] Required := by
  refine advance 3 5 ?_ step350332
  decide +kernel

theorem step256389 : Forces 13 101 13 [1,2,0,8,5,0,6,12,10,9,7,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168916 : Forces 13 101 12 [1,2,0,8,5,0,6,0,10,9,7,4] [] Required := by
  refine splitGap ?_ step256386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256387⟩, True.intro⟩, True.intro⟩, step256388⟩, True.intro⟩, step256389⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102951 : Forces 13 101 11 [1,2,0,8,5,0,6,0,10,9,7,4] [] Required := by
  refine advance 10 12 ?_ step168916
  decide +kernel

theorem step51959 : Forces 13 101 10 [1,2,0,8,5,0,6,0,0,9,7,4] [] Required := by
  refine splitGap ?_ step102947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102948⟩, True.intro⟩, True.intro⟩, step102949⟩, True.intro⟩, step102950⟩, step102951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23259 : Forces 13 101 9 [1,2,0,8,5,0,6,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step51954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51955⟩, True.intro⟩, True.intro⟩, step51956⟩, True.intro⟩, step51957⟩, step51958⟩, step51959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51960 : Forces 13 101 10 [1,2,0,0,5,8,6,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step51961 : Forces 13 101 10 [1,2,9,0,5,8,6,0,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51962 : Forces 13 101 10 [1,2,0,9,5,8,6,0,0,0,7,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step51963 : Forces 13 101 10 [1,2,0,0,5,8,6,9,0,0,7,4] [] Required := by
  refine priced 10007 [(385,p 0x1964c4a0624e2d2614929344718838c2),(128,p 0x657292812938d1c318818c2),(1154,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step102952 : Forces 13 101 11 [1,2,0,0,5,8,6,0,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step102953 : Forces 13 101 11 [1,2,10,0,5,8,6,0,9,0,7,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step102954 : Forces 13 101 11 [1,2,0,10,5,8,6,0,9,0,7,4] [] Required := by
  refine priced 10005 [(667,p 0xc98a4992d0714830941442083c718838c2),(2000,p 0x5294)] ?_
  decide +kernel

theorem step102955 : Forces 13 101 11 [1,2,0,0,5,8,6,10,9,0,7,4] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step102956 : Forces 13 101 11 [1,2,0,0,5,8,6,0,9,10,7,4] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step51964 : Forces 13 101 10 [1,2,0,0,5,8,6,0,9,0,7,4] [] Required := by
  refine splitGap ?_ step102952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102953⟩, step102954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102955⟩, True.intro⟩, step102956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51965 : Forces 13 101 10 [1,2,0,0,5,8,6,0,0,9,7,4] [] Required := by
  refine priced 9 [(1,p 0x5d3210710830d1c318818c2),(1,p 0x2a990838d1c318818c2),(1,p 0x2a890838d1c318818c2)] ?_
  decide +kernel

theorem step23260 : Forces 13 101 9 [1,2,0,0,5,8,6,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step51960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51961⟩, step51962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51963⟩, step51964⟩, step51965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51966 : Forces 13 101 10 [1,2,0,0,5,0,6,8,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step51967 : Forces 13 101 10 [1,2,9,0,5,0,6,8,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step51968 : Forces 13 101 10 [1,2,0,9,5,0,6,8,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step51969 : Forces 13 101 10 [1,2,0,0,5,9,6,8,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step102957 : Forces 13 101 11 [1,2,0,0,5,0,6,8,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step102958 : Forces 13 101 11 [1,2,10,0,5,0,6,8,9,0,7,4] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step102959 : Forces 13 101 11 [1,2,0,10,5,0,6,8,9,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step102960 : Forces 13 101 11 [1,2,0,0,5,10,6,8,9,0,7,4] [] Required := by
  refine priced 9999 [(833,p 0x3262922d4814a38f2c518828c2),(834,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step102961 : Forces 13 101 11 [1,2,0,0,5,0,6,8,9,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51970 : Forces 13 101 10 [1,2,0,0,5,0,6,8,9,0,7,4] [] Required := by
  refine splitGap ?_ step102957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102958⟩, step102959⟩, True.intro⟩, step102960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102962 : Forces 13 101 11 [1,2,0,0,5,0,6,8,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step102963 : Forces 13 101 11 [1,2,10,0,5,0,6,8,0,9,7,4] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step256390 : Forces 13 101 13 [1,2,0,10,5,0,6,8,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256391 : Forces 13 101 13 [1,2,12,10,5,0,6,8,0,9,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step350333 : Forces 13 101 14 [1,2,0,10,5,12,6,8,0,9,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350334 : Forces 13 101 14 [1,2,13,10,5,12,6,8,0,9,7,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step350335 : Forces 13 101 14 [1,2,0,10,5,12,6,8,13,9,7,4] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step256392 : Forces 13 101 13 [1,2,0,10,5,12,6,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step350333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256393 : Forces 13 101 13 [1,2,0,10,5,0,6,8,12,9,7,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step168917 : Forces 13 101 12 [1,2,0,10,5,0,6,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step256390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256391⟩, True.intro⟩, True.intro⟩, step256392⟩, True.intro⟩, True.intro⟩, step256393⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102964 : Forces 13 101 11 [1,2,0,10,5,0,6,8,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step168917
  decide +kernel

theorem step102965 : Forces 13 101 11 [1,2,0,0,5,10,6,8,0,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step102966 : Forces 13 101 11 [1,2,0,0,5,0,6,8,10,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step51971 : Forces 13 101 10 [1,2,0,0,5,0,6,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step102962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102963⟩, step102964⟩, True.intro⟩, step102965⟩, True.intro⟩, True.intro⟩, step102966⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23261 : Forces 13 101 9 [1,2,0,0,5,0,6,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step51966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51967⟩, step51968⟩, True.intro⟩, step51969⟩, True.intro⟩, True.intro⟩, step51970⟩, step51971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51972 : Forces 13 101 10 [1,2,0,0,5,0,6,0,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step51973 : Forces 13 101 10 [1,2,9,0,5,0,6,0,8,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step102967 : Forces 13 101 11 [1,2,0,9,5,0,6,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step102968 : Forces 13 101 11 [1,2,10,9,5,0,6,0,8,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step256394 : Forces 13 101 13 [1,2,0,9,5,10,6,0,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step256395 : Forces 13 101 13 [1,2,12,9,5,10,6,0,8,0,7,4] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step256396 : Forces 13 101 13 [1,2,0,9,5,10,6,12,8,0,7,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step350336 : Forces 13 101 14 [1,2,0,9,5,10,6,0,8,12,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step350337 : Forces 13 101 14 [1,2,13,9,5,10,6,0,8,12,7,4] [] Required := by
  refine collision 2 5 8 11 27 ?_
  decide +kernel

theorem step350338 : Forces 13 101 14 [1,2,0,9,5,10,6,13,8,12,7,4] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step256397 : Forces 13 101 13 [1,2,0,9,5,10,6,0,8,12,7,4] [] Required := by
  refine splitGap ?_ step350336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350337⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168918 : Forces 13 101 12 [1,2,0,9,5,10,6,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step256394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256396⟩, True.intro⟩, step256397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102969 : Forces 13 101 11 [1,2,0,9,5,10,6,0,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168918
  decide +kernel

theorem step102970 : Forces 13 101 11 [1,2,0,9,5,0,6,10,8,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step256398 : Forces 13 101 13 [1,2,0,9,5,0,6,0,8,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256399 : Forces 13 101 13 [1,2,12,9,5,0,6,0,8,10,7,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step256400 : Forces 13 101 13 [1,2,0,9,5,12,6,0,8,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step256401 : Forces 13 101 13 [1,2,0,9,5,0,6,12,8,10,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168919 : Forces 13 101 12 [1,2,0,9,5,0,6,0,8,10,7,4] [] Required := by
  refine splitGap ?_ step256398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256399⟩, True.intro⟩, True.intro⟩, step256400⟩, True.intro⟩, step256401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102971 : Forces 13 101 11 [1,2,0,9,5,0,6,0,8,10,7,4] [] Required := by
  refine advance 10 12 ?_ step168919
  decide +kernel

theorem step51974 : Forces 13 101 10 [1,2,0,9,5,0,6,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step102967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102968⟩, True.intro⟩, True.intro⟩, step102969⟩, True.intro⟩, step102970⟩, True.intro⟩, step102971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102972 : Forces 13 101 11 [1,2,0,0,5,9,6,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step102973 : Forces 13 101 11 [1,2,10,0,5,9,6,0,8,0,7,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step102974 : Forces 13 101 11 [1,2,0,10,5,9,6,0,8,0,7,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step102975 : Forces 13 101 11 [1,2,0,0,5,9,6,10,8,0,7,4] [] Required := by
  refine priced 9999 [(833,p 0x3262922d4814a38f2c518828c2),(834,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step256402 : Forces 13 101 13 [1,2,0,0,5,9,6,0,8,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step256403 : Forces 13 101 13 [1,2,12,0,5,9,6,0,8,10,7,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step256404 : Forces 13 101 13 [1,2,0,12,5,9,6,0,8,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step256405 : Forces 13 101 13 [1,2,0,0,5,9,6,12,8,10,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168920 : Forces 13 101 12 [1,2,0,0,5,9,6,0,8,10,7,4] [] Required := by
  refine splitGap ?_ step256402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256403⟩, step256404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102976 : Forces 13 101 11 [1,2,0,0,5,9,6,0,8,10,7,4] [] Required := by
  refine advance 10 12 ?_ step168920
  decide +kernel

theorem step51975 : Forces 13 101 10 [1,2,0,0,5,9,6,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step102972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102973⟩, step102974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102975⟩, True.intro⟩, step102976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102977 : Forces 13 101 11 [1,2,0,0,5,0,6,9,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step404532 : Forces 13 101 15 [1,2,10,0,5,0,6,9,8,0,7,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step404533 : Forces 13 101 15 [1,2,10,14,5,0,6,9,8,0,7,4] [] Required := by
  refine priced 10003 [(952,p 0x64c52452904c83143188),(477,p 0x326292294822398a)] ?_
  decide +kernel

theorem step444572 : Forces 13 101 17 [1,2,10,0,5,14,6,9,8,0,7,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444573 : Forces 13 101 17 [1,2,10,16,5,14,6,9,8,0,7,4] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step444574 : Forces 13 101 17 [1,2,10,0,5,14,6,9,8,16,7,4] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step432456 : Forces 13 101 16 [1,2,10,0,5,14,6,9,8,0,7,4] [] Required := by
  refine splitGap ?_ step444572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404534 : Forces 13 101 15 [1,2,10,0,5,14,6,9,8,0,7,4] [] Required := by
  refine advance 6 8 ?_ step432456
  decide +kernel

theorem step444575 : Forces 13 101 17 [1,2,10,0,5,0,6,9,8,14,7,4] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444576 : Forces 13 101 17 [1,2,10,16,5,0,6,9,8,14,7,4] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step444577 : Forces 13 101 17 [1,2,10,0,5,16,6,9,8,14,7,4] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step432457 : Forces 13 101 16 [1,2,10,0,5,0,6,9,8,14,7,4] [] Required := by
  refine splitGap ?_ step444575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444576⟩, True.intro⟩, step444577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404535 : Forces 13 101 15 [1,2,10,0,5,0,6,9,8,14,7,4] [] Required := by
  refine advance 6 8 ?_ step432457
  decide +kernel

theorem step350339 : Forces 13 101 14 [1,2,10,0,5,0,6,9,8,0,7,4] [] Required := by
  refine splitGap ?_ step404532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404533⟩, True.intro⟩, step404534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256406 : Forces 13 101 13 [1,2,10,0,5,0,6,9,8,0,7,4] [] Required := by
  refine advance 0 3 ?_ step350339
  decide +kernel

theorem step168921 : Forces 13 101 12 [1,2,10,0,5,0,6,9,8,0,7,4] [] Required := by
  refine advance 1 3 ?_ step256406
  decide +kernel

theorem step102978 : Forces 13 101 11 [1,2,10,0,5,0,6,9,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step168921
  decide +kernel

theorem step102979 : Forces 13 101 11 [1,2,0,10,5,0,6,9,8,0,7,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step102980 : Forces 13 101 11 [1,2,0,0,5,10,6,9,8,0,7,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step102981 : Forces 13 101 11 [1,2,0,0,5,0,6,9,8,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51976 : Forces 13 101 10 [1,2,0,0,5,0,6,9,8,0,7,4] [] Required := by
  refine splitGap ?_ step102977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102978⟩, step102979⟩, True.intro⟩, step102980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102982 : Forces 13 101 11 [1,2,0,0,5,0,6,0,8,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step102983 : Forces 13 101 11 [1,2,10,0,5,0,6,0,8,9,7,4] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step256407 : Forces 13 101 13 [1,2,0,10,5,0,6,0,8,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256408 : Forces 13 101 13 [1,2,12,10,5,0,6,0,8,9,7,4] [] Required := by
  refine collision 1 4 8 11 24 ?_
  decide +kernel

theorem step256409 : Forces 13 101 13 [1,2,0,10,5,12,6,0,8,9,7,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step256410 : Forces 13 101 13 [1,2,0,10,5,0,6,12,8,9,7,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step168922 : Forces 13 101 12 [1,2,0,10,5,0,6,0,8,9,7,4] [] Required := by
  refine splitGap ?_ step256407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256408⟩, True.intro⟩, True.intro⟩, step256409⟩, True.intro⟩, step256410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102984 : Forces 13 101 11 [1,2,0,10,5,0,6,0,8,9,7,4] [] Required := by
  refine advance 10 12 ?_ step168922
  decide +kernel

theorem step102985 : Forces 13 101 11 [1,2,0,0,5,10,6,0,8,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step102986 : Forces 13 101 11 [1,2,0,0,5,0,6,10,8,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step51977 : Forces 13 101 10 [1,2,0,0,5,0,6,0,8,9,7,4] [] Required := by
  refine splitGap ?_ step102982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102983⟩, step102984⟩, True.intro⟩, step102985⟩, True.intro⟩, step102986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23262 : Forces 13 101 9 [1,2,0,0,5,0,6,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step51972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51973⟩, step51974⟩, True.intro⟩, step51975⟩, True.intro⟩, step51976⟩, True.intro⟩, step51977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51978 : Forces 13 101 10 [1,2,0,0,5,0,6,0,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step51979 : Forces 13 101 10 [1,2,9,0,5,0,6,0,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step102987 : Forces 13 101 11 [1,2,0,9,5,0,6,0,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step102988 : Forces 13 101 11 [1,2,10,9,5,0,6,0,0,8,7,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step102989 : Forces 13 101 11 [1,2,0,9,5,10,6,0,0,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step256411 : Forces 13 101 13 [1,2,0,9,5,0,6,10,0,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256412 : Forces 13 101 13 [1,2,12,9,5,0,6,10,0,8,7,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step350340 : Forces 13 101 14 [1,2,0,9,5,12,6,10,0,8,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350341 : Forces 13 101 14 [1,2,13,9,5,12,6,10,0,8,7,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350342 : Forces 13 101 14 [1,2,0,9,5,12,6,10,13,8,7,4] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step256413 : Forces 13 101 13 [1,2,0,9,5,12,6,10,0,8,7,4] [] Required := by
  refine splitGap ?_ step350340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256414 : Forces 13 101 13 [1,2,0,9,5,0,6,10,12,8,7,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168923 : Forces 13 101 12 [1,2,0,9,5,0,6,10,0,8,7,4] [] Required := by
  refine splitGap ?_ step256411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256412⟩, True.intro⟩, True.intro⟩, step256413⟩, True.intro⟩, True.intro⟩, step256414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102990 : Forces 13 101 11 [1,2,0,9,5,0,6,10,0,8,7,4] [] Required := by
  refine advance 10 12 ?_ step168923
  decide +kernel

theorem step256415 : Forces 13 101 13 [1,2,0,9,5,0,6,0,10,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step256416 : Forces 13 101 13 [1,2,12,9,5,0,6,0,10,8,7,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step256417 : Forces 13 101 13 [1,2,0,9,5,12,6,0,10,8,7,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step256418 : Forces 13 101 13 [1,2,0,9,5,0,6,12,10,8,7,4] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step168924 : Forces 13 101 12 [1,2,0,9,5,0,6,0,10,8,7,4] [] Required := by
  refine splitGap ?_ step256415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256416⟩, True.intro⟩, True.intro⟩, step256417⟩, True.intro⟩, step256418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102991 : Forces 13 101 11 [1,2,0,9,5,0,6,0,10,8,7,4] [] Required := by
  refine advance 10 12 ?_ step168924
  decide +kernel

theorem step51980 : Forces 13 101 10 [1,2,0,9,5,0,6,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step102987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102988⟩, True.intro⟩, True.intro⟩, step102989⟩, True.intro⟩, step102990⟩, step102991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51981 : Forces 13 101 10 [1,2,0,0,5,9,6,0,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step51982 : Forces 13 101 10 [1,2,0,0,5,0,6,9,0,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step102992 : Forces 13 101 11 [1,2,0,0,5,0,6,0,9,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step102993 : Forces 13 101 11 [1,2,10,0,5,0,6,0,9,8,7,4] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step102994 : Forces 13 101 11 [1,2,0,10,5,0,6,0,9,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step102995 : Forces 13 101 11 [1,2,0,0,5,10,6,0,9,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step102996 : Forces 13 101 11 [1,2,0,0,5,0,6,10,9,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step51983 : Forces 13 101 10 [1,2,0,0,5,0,6,0,9,8,7,4] [] Required := by
  refine splitGap ?_ step102992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102993⟩, step102994⟩, True.intro⟩, step102995⟩, True.intro⟩, step102996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23263 : Forces 13 101 9 [1,2,0,0,5,0,6,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step51978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51979⟩, step51980⟩, True.intro⟩, step51981⟩, True.intro⟩, step51982⟩, step51983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10740 : Forces 13 101 8 [1,2,0,0,5,0,6,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step23257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23258⟩, step23259⟩, True.intro⟩, step23260⟩, True.intro⟩, step23261⟩, step23262⟩, step23263⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
