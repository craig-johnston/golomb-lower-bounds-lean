import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23719 : Forces 13 101 9 [1,2,0,0,6,0,5,0,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step23720 : Forces 13 101 9 [1,2,8,0,6,0,5,0,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step53010 : Forces 13 101 10 [1,2,0,8,6,0,5,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step53011 : Forces 13 101 10 [1,2,9,8,6,0,5,0,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53012 : Forces 13 101 10 [1,2,0,8,6,9,5,0,0,0,7,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step53013 : Forces 13 101 10 [1,2,0,8,6,0,5,9,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step103990 : Forces 13 101 11 [1,2,0,8,6,0,5,0,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step103991 : Forces 13 101 11 [1,2,10,8,6,0,5,0,9,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step103992 : Forces 13 101 11 [1,2,0,8,6,10,5,0,9,0,7,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2),(6,p 0x5294)] ?_
  decide +kernel

theorem step103993 : Forces 13 101 11 [1,2,0,8,6,0,5,10,9,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step257346 : Forces 13 101 13 [1,2,0,8,6,0,5,0,9,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257347 : Forces 13 101 13 [1,2,12,8,6,0,5,0,9,10,7,4] [] Required := by
  refine collision 2 5 8 11 26 ?_
  decide +kernel

theorem step257348 : Forces 13 101 13 [1,2,0,8,6,12,5,0,9,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step257349 : Forces 13 101 13 [1,2,0,8,6,0,5,12,9,10,7,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step169693 : Forces 13 101 12 [1,2,0,8,6,0,5,0,9,10,7,4] [] Required := by
  refine splitGap ?_ step257346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257347⟩, True.intro⟩, True.intro⟩, step257348⟩, True.intro⟩, step257349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103994 : Forces 13 101 11 [1,2,0,8,6,0,5,0,9,10,7,4] [] Required := by
  refine advance 10 12 ?_ step169693
  decide +kernel

theorem step53014 : Forces 13 101 10 [1,2,0,8,6,0,5,0,9,0,7,4] [] Required := by
  refine splitGap ?_ step103990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103991⟩, True.intro⟩, True.intro⟩, step103992⟩, True.intro⟩, step103993⟩, True.intro⟩, step103994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103995 : Forces 13 101 11 [1,2,0,8,6,0,5,0,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step103996 : Forces 13 101 11 [1,2,10,8,6,0,5,0,0,9,7,4] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step103997 : Forces 13 101 11 [1,2,0,8,6,10,5,0,0,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step257350 : Forces 13 101 13 [1,2,0,8,6,0,5,10,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257351 : Forces 13 101 13 [1,2,12,8,6,0,5,10,0,9,7,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step350597 : Forces 13 101 14 [1,2,0,8,6,12,5,10,0,9,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350598 : Forces 13 101 14 [1,2,13,8,6,12,5,10,0,9,7,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step350599 : Forces 13 101 14 [1,2,0,8,6,12,5,10,13,9,7,4] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step257352 : Forces 13 101 13 [1,2,0,8,6,12,5,10,0,9,7,4] [] Required := by
  refine splitGap ?_ step350597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257353 : Forces 13 101 13 [1,2,0,8,6,0,5,10,12,9,7,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step169694 : Forces 13 101 12 [1,2,0,8,6,0,5,10,0,9,7,4] [] Required := by
  refine splitGap ?_ step257350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257351⟩, True.intro⟩, True.intro⟩, step257352⟩, True.intro⟩, True.intro⟩, step257353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103998 : Forces 13 101 11 [1,2,0,8,6,0,5,10,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169694
  decide +kernel

theorem step257354 : Forces 13 101 13 [1,2,0,8,6,0,5,0,10,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257355 : Forces 13 101 13 [1,2,12,8,6,0,5,0,10,9,7,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step257356 : Forces 13 101 13 [1,2,0,8,6,12,5,0,10,9,7,4] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step257357 : Forces 13 101 13 [1,2,0,8,6,0,5,12,10,9,7,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step169695 : Forces 13 101 12 [1,2,0,8,6,0,5,0,10,9,7,4] [] Required := by
  refine splitGap ?_ step257354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257355⟩, True.intro⟩, True.intro⟩, step257356⟩, True.intro⟩, step257357⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103999 : Forces 13 101 11 [1,2,0,8,6,0,5,0,10,9,7,4] [] Required := by
  refine advance 10 12 ?_ step169695
  decide +kernel

theorem step53015 : Forces 13 101 10 [1,2,0,8,6,0,5,0,0,9,7,4] [] Required := by
  refine splitGap ?_ step103995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103996⟩, True.intro⟩, True.intro⟩, step103997⟩, True.intro⟩, step103998⟩, step103999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23721 : Forces 13 101 9 [1,2,0,8,6,0,5,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step53010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53011⟩, True.intro⟩, True.intro⟩, step53012⟩, True.intro⟩, step53013⟩, step53014⟩, step53015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53016 : Forces 13 101 10 [1,2,0,0,6,8,5,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step53017 : Forces 13 101 10 [1,2,9,0,6,8,5,0,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53018 : Forces 13 101 10 [1,2,0,9,6,8,5,0,0,0,7,4] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step53019 : Forces 13 101 10 [1,2,0,0,6,8,5,9,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step104000 : Forces 13 101 11 [1,2,0,0,6,8,5,0,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step104001 : Forces 13 101 11 [1,2,10,0,6,8,5,0,9,0,7,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step104002 : Forces 13 101 11 [1,2,0,10,6,8,5,0,9,0,7,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2),(6,p 0x5294)] ?_
  decide +kernel

theorem step104003 : Forces 13 101 11 [1,2,0,0,6,8,5,10,9,0,7,4] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step104004 : Forces 13 101 11 [1,2,0,0,6,8,5,0,9,10,7,4] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step53020 : Forces 13 101 10 [1,2,0,0,6,8,5,0,9,0,7,4] [] Required := by
  refine splitGap ?_ step104000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104001⟩, step104002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104003⟩, True.intro⟩, step104004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104005 : Forces 13 101 11 [1,2,0,0,6,8,5,0,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e250610828f2c518828c2),(1,p 0x653250710830d24418820c2),(1,p 0x26990838b1c318818c2)] ?_
  decide +kernel

theorem step104006 : Forces 13 101 11 [1,2,10,0,6,8,5,0,0,9,7,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step104007 : Forces 13 101 11 [1,2,0,10,6,8,5,0,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step104008 : Forces 13 101 11 [1,2,0,0,6,8,5,10,0,9,7,4] [] Required := by
  refine priced 10001 [(1667,p 0xb92940b1c318818c2),(1666,p 0x12948b1c318818c2),(1667,p 0x94a42108)] ?_
  decide +kernel

theorem step104009 : Forces 13 101 11 [1,2,0,0,6,8,5,0,10,9,7,4] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step53021 : Forces 13 101 10 [1,2,0,0,6,8,5,0,0,9,7,4] [] Required := by
  refine splitGap ?_ step104005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104006⟩, step104007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104008⟩, step104009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23722 : Forces 13 101 9 [1,2,0,0,6,8,5,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step53016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53017⟩, step53018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53019⟩, step53020⟩, step53021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53022 : Forces 13 101 10 [1,2,0,0,6,0,5,8,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53023 : Forces 13 101 10 [1,2,9,0,6,0,5,8,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step104010 : Forces 13 101 11 [1,2,0,9,6,0,5,8,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104011 : Forces 13 101 11 [1,2,10,9,6,0,5,8,0,0,7,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step104012 : Forces 13 101 11 [1,2,0,9,6,10,5,8,0,0,7,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step104013 : Forces 13 101 11 [1,2,0,9,6,0,5,8,10,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step257358 : Forces 13 101 13 [1,2,0,9,6,0,5,8,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257359 : Forces 13 101 13 [1,2,12,9,6,0,5,8,0,10,7,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step257360 : Forces 13 101 13 [1,2,0,9,6,12,5,8,0,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step257361 : Forces 13 101 13 [1,2,0,9,6,0,5,8,12,10,7,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step169696 : Forces 13 101 12 [1,2,0,9,6,0,5,8,0,10,7,4] [] Required := by
  refine splitGap ?_ step257358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257359⟩, True.intro⟩, True.intro⟩, step257360⟩, True.intro⟩, True.intro⟩, step257361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104014 : Forces 13 101 11 [1,2,0,9,6,0,5,8,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step169696
  decide +kernel

theorem step53024 : Forces 13 101 10 [1,2,0,9,6,0,5,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step104010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104011⟩, True.intro⟩, True.intro⟩, step104012⟩, True.intro⟩, True.intro⟩, step104013⟩, step104014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53025 : Forces 13 101 10 [1,2,0,0,6,9,5,8,0,0,7,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step104015 : Forces 13 101 11 [1,2,0,0,6,0,5,8,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step104016 : Forces 13 101 11 [1,2,10,0,6,0,5,8,9,0,7,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step104017 : Forces 13 101 11 [1,2,0,10,6,0,5,8,9,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step104018 : Forces 13 101 11 [1,2,0,0,6,10,5,8,9,0,7,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step104019 : Forces 13 101 11 [1,2,0,0,6,0,5,8,9,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step53026 : Forces 13 101 10 [1,2,0,0,6,0,5,8,9,0,7,4] [] Required := by
  refine splitGap ?_ step104015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104016⟩, step104017⟩, True.intro⟩, step104018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104020 : Forces 13 101 11 [1,2,0,0,6,0,5,8,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104021 : Forces 13 101 11 [1,2,10,0,6,0,5,8,0,9,7,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step104022 : Forces 13 101 11 [1,2,0,10,6,0,5,8,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step104023 : Forces 13 101 11 [1,2,0,0,6,10,5,8,0,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step104024 : Forces 13 101 11 [1,2,0,0,6,0,5,8,10,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step53027 : Forces 13 101 10 [1,2,0,0,6,0,5,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step104020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104021⟩, step104022⟩, True.intro⟩, step104023⟩, True.intro⟩, True.intro⟩, step104024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23723 : Forces 13 101 9 [1,2,0,0,6,0,5,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step53022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53023⟩, step53024⟩, True.intro⟩, step53025⟩, True.intro⟩, True.intro⟩, step53026⟩, step53027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53028 : Forces 13 101 10 [1,2,0,0,6,0,5,0,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step53029 : Forces 13 101 10 [1,2,9,0,6,0,5,0,8,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step104025 : Forces 13 101 11 [1,2,0,9,6,0,5,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104026 : Forces 13 101 11 [1,2,10,9,6,0,5,0,8,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step104027 : Forces 13 101 11 [1,2,0,9,6,10,5,0,8,0,7,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step104028 : Forces 13 101 11 [1,2,0,9,6,0,5,10,8,0,7,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step257362 : Forces 13 101 13 [1,2,0,9,6,0,5,0,8,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257363 : Forces 13 101 13 [1,2,12,9,6,0,5,0,8,10,7,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step257364 : Forces 13 101 13 [1,2,0,9,6,12,5,0,8,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step257365 : Forces 13 101 13 [1,2,0,9,6,0,5,12,8,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step169697 : Forces 13 101 12 [1,2,0,9,6,0,5,0,8,10,7,4] [] Required := by
  refine splitGap ?_ step257362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257363⟩, True.intro⟩, True.intro⟩, step257364⟩, True.intro⟩, step257365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104029 : Forces 13 101 11 [1,2,0,9,6,0,5,0,8,10,7,4] [] Required := by
  refine advance 10 12 ?_ step169697
  decide +kernel

theorem step53030 : Forces 13 101 10 [1,2,0,9,6,0,5,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step104025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104026⟩, True.intro⟩, True.intro⟩, step104027⟩, True.intro⟩, step104028⟩, True.intro⟩, step104029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104030 : Forces 13 101 11 [1,2,0,0,6,9,5,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step104031 : Forces 13 101 11 [1,2,10,0,6,9,5,0,8,0,7,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step257366 : Forces 13 101 13 [1,2,0,10,6,9,5,0,8,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257367 : Forces 13 101 13 [1,2,12,10,6,9,5,0,8,0,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257368 : Forces 13 101 13 [1,2,0,10,6,9,5,12,8,0,7,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step257369 : Forces 13 101 13 [1,2,0,10,6,9,5,0,8,12,7,4] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step169698 : Forces 13 101 12 [1,2,0,10,6,9,5,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step257366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257368⟩, True.intro⟩, step257369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104032 : Forces 13 101 11 [1,2,0,10,6,9,5,0,8,0,7,4] [] Required := by
  refine advance 10 12 ?_ step169698
  decide +kernel

theorem step104033 : Forces 13 101 11 [1,2,0,0,6,9,5,10,8,0,7,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step257370 : Forces 13 101 13 [1,2,0,0,6,9,5,0,8,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step257371 : Forces 13 101 13 [1,2,12,0,6,9,5,0,8,10,7,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257372 : Forces 13 101 13 [1,2,0,12,6,9,5,0,8,10,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step257373 : Forces 13 101 13 [1,2,0,0,6,9,5,12,8,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step169699 : Forces 13 101 12 [1,2,0,0,6,9,5,0,8,10,7,4] [] Required := by
  refine splitGap ?_ step257370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257371⟩, step257372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104034 : Forces 13 101 11 [1,2,0,0,6,9,5,0,8,10,7,4] [] Required := by
  refine advance 10 12 ?_ step169699
  decide +kernel

theorem step53031 : Forces 13 101 10 [1,2,0,0,6,9,5,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step104030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104031⟩, step104032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104033⟩, True.intro⟩, step104034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104035 : Forces 13 101 11 [1,2,0,0,6,0,5,9,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step104036 : Forces 13 101 11 [1,2,10,0,6,0,5,9,8,0,7,4] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step104037 : Forces 13 101 11 [1,2,0,10,6,0,5,9,8,0,7,4] [] Required := by
  refine priced 10000 [(222,p 0xc98a48c5205a8e4c831441882c518828c2),(445,p 0xc98a48b520528e4c831441882c518828c2),(222,p 0xc98a48b520528e4c831439882c518828c2),(222,p 0x64c524529044731431882c518828c2)] ?_
  decide +kernel

theorem step104038 : Forces 13 101 11 [1,2,0,0,6,10,5,9,8,0,7,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step104039 : Forces 13 101 11 [1,2,0,0,6,0,5,9,8,10,7,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step53032 : Forces 13 101 10 [1,2,0,0,6,0,5,9,8,0,7,4] [] Required := by
  refine splitGap ?_ step104035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104036⟩, step104037⟩, True.intro⟩, step104038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104040 : Forces 13 101 11 [1,2,0,0,6,0,5,0,8,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step104041 : Forces 13 101 11 [1,2,10,0,6,0,5,0,8,9,7,4] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step104042 : Forces 13 101 11 [1,2,0,10,6,0,5,0,8,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step104043 : Forces 13 101 11 [1,2,0,0,6,10,5,0,8,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step104044 : Forces 13 101 11 [1,2,0,0,6,0,5,10,8,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step53033 : Forces 13 101 10 [1,2,0,0,6,0,5,0,8,9,7,4] [] Required := by
  refine splitGap ?_ step104040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104041⟩, step104042⟩, True.intro⟩, step104043⟩, True.intro⟩, step104044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23724 : Forces 13 101 9 [1,2,0,0,6,0,5,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step53028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53029⟩, step53030⟩, True.intro⟩, step53031⟩, True.intro⟩, step53032⟩, True.intro⟩, step53033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53034 : Forces 13 101 10 [1,2,0,0,6,0,5,0,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step53035 : Forces 13 101 10 [1,2,9,0,6,0,5,0,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step53036 : Forces 13 101 10 [1,2,0,9,6,0,5,0,0,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step53037 : Forces 13 101 10 [1,2,0,0,6,9,5,0,0,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step104045 : Forces 13 101 11 [1,2,0,0,6,0,5,9,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104046 : Forces 13 101 11 [1,2,10,0,6,0,5,9,0,8,7,4] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step257374 : Forces 13 101 13 [1,2,0,10,6,0,5,9,0,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257375 : Forces 13 101 13 [1,2,12,10,6,0,5,9,0,8,7,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step350600 : Forces 13 101 14 [1,2,0,10,6,12,5,9,0,8,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350601 : Forces 13 101 14 [1,2,13,10,6,12,5,9,0,8,7,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350602 : Forces 13 101 14 [1,2,0,10,6,12,5,9,13,8,7,4] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step257376 : Forces 13 101 13 [1,2,0,10,6,12,5,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step350600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257377 : Forces 13 101 13 [1,2,0,10,6,0,5,9,12,8,7,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step169700 : Forces 13 101 12 [1,2,0,10,6,0,5,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step257374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257375⟩, True.intro⟩, True.intro⟩, step257376⟩, True.intro⟩, True.intro⟩, step257377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104047 : Forces 13 101 11 [1,2,0,10,6,0,5,9,0,8,7,4] [] Required := by
  refine advance 10 12 ?_ step169700
  decide +kernel

theorem step104048 : Forces 13 101 11 [1,2,0,0,6,10,5,9,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step104049 : Forces 13 101 11 [1,2,0,0,6,0,5,9,10,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step53038 : Forces 13 101 10 [1,2,0,0,6,0,5,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step104045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104046⟩, step104047⟩, True.intro⟩, step104048⟩, True.intro⟩, True.intro⟩, step104049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104050 : Forces 13 101 11 [1,2,0,0,6,0,5,0,9,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step104051 : Forces 13 101 11 [1,2,10,0,6,0,5,0,9,8,7,4] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step257378 : Forces 13 101 13 [1,2,0,10,6,0,5,0,9,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257379 : Forces 13 101 13 [1,2,12,10,6,0,5,0,9,8,7,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step257380 : Forces 13 101 13 [1,2,0,10,6,12,5,0,9,8,7,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step257381 : Forces 13 101 13 [1,2,0,10,6,0,5,12,9,8,7,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step169701 : Forces 13 101 12 [1,2,0,10,6,0,5,0,9,8,7,4] [] Required := by
  refine splitGap ?_ step257378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257379⟩, True.intro⟩, True.intro⟩, step257380⟩, True.intro⟩, step257381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104052 : Forces 13 101 11 [1,2,0,10,6,0,5,0,9,8,7,4] [] Required := by
  refine advance 10 12 ?_ step169701
  decide +kernel

theorem step104053 : Forces 13 101 11 [1,2,0,0,6,10,5,0,9,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step104054 : Forces 13 101 11 [1,2,0,0,6,0,5,10,9,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step53039 : Forces 13 101 10 [1,2,0,0,6,0,5,0,9,8,7,4] [] Required := by
  refine splitGap ?_ step104050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104051⟩, step104052⟩, True.intro⟩, step104053⟩, True.intro⟩, step104054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23725 : Forces 13 101 9 [1,2,0,0,6,0,5,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step53034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53035⟩, step53036⟩, True.intro⟩, step53037⟩, True.intro⟩, step53038⟩, step53039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10844 : Forces 13 101 8 [1,2,0,0,6,0,5,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step23719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23720⟩, step23721⟩, True.intro⟩, step23722⟩, True.intro⟩, step23723⟩, step23724⟩, step23725⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
