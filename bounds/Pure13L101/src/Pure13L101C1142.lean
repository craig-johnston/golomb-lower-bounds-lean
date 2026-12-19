import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step135904 : Forces 13 101 11 [1,4,0,0,3,9,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step212741 : Forces 13 101 12 [1,4,10,0,3,9,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step212742 : Forces 13 101 12 [1,4,10,11,3,9,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step378444 : Forces 13 101 14 [1,4,10,0,3,9,11,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step378445 : Forces 13 101 14 [1,4,10,13,3,9,11,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step378446 : Forces 13 101 14 [1,4,10,0,3,9,11,13,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step378447 : Forces 13 101 14 [1,4,10,0,3,9,11,0,7,13,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step305489 : Forces 13 101 13 [1,4,10,0,3,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step378444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378446⟩, True.intro⟩, step378447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212743 : Forces 13 101 12 [1,4,10,0,3,9,11,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305489
  decide +kernel

theorem step378448 : Forces 13 101 14 [1,4,10,0,3,9,0,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378449 : Forces 13 101 14 [1,4,10,13,3,9,0,11,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x64c52462904c839841ca),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step446836 : Forces 13 101 17 [1,4,10,0,3,9,13,11,7,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446837 : Forces 13 101 17 [1,4,10,16,3,9,13,11,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step446838 : Forces 13 101 17 [1,4,10,0,3,9,13,11,7,16,6,2] [] Required := by
  refine collision 6 8 9 12 24 ?_
  decide +kernel

theorem step438811 : Forces 13 101 16 [1,4,10,0,3,9,13,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step446836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419083 : Forces 13 101 15 [1,4,10,0,3,9,13,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step438811
  decide +kernel

theorem step378450 : Forces 13 101 14 [1,4,10,0,3,9,13,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step419083
  decide +kernel

theorem step446839 : Forces 13 101 17 [1,4,10,0,3,9,0,11,7,13,6,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step446840 : Forces 13 101 17 [1,4,10,16,3,9,0,11,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step446841 : Forces 13 101 17 [1,4,10,0,3,9,16,11,7,13,6,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step438812 : Forces 13 101 16 [1,4,10,0,3,9,0,11,7,13,6,2] [] Required := by
  refine splitGap ?_ step446839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446840⟩, True.intro⟩, True.intro⟩, step446841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419084 : Forces 13 101 15 [1,4,10,0,3,9,0,11,7,13,6,2] [] Required := by
  refine advance 0 3 ?_ step438812
  decide +kernel

theorem step378451 : Forces 13 101 14 [1,4,10,0,3,9,0,11,7,13,6,2] [] Required := by
  refine advance 1 3 ?_ step419084
  decide +kernel

theorem step305490 : Forces 13 101 13 [1,4,10,0,3,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step378448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378449⟩, True.intro⟩, True.intro⟩, step378450⟩, True.intro⟩, True.intro⟩, step378451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212744 : Forces 13 101 12 [1,4,10,0,3,9,0,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305490
  decide +kernel

theorem step212745 : Forces 13 101 12 [1,4,10,0,3,9,0,0,7,11,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x134473982908),(1666,p 0x133c73982908),(1667,p 0x44739c2908)] ?_
  decide +kernel

theorem step135905 : Forces 13 101 11 [1,4,10,0,3,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step212741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212742⟩, True.intro⟩, True.intro⟩, step212743⟩, step212744⟩, True.intro⟩, step212745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212746 : Forces 13 101 12 [1,4,0,10,3,9,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step212747 : Forces 13 101 12 [1,4,11,10,3,9,0,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step419085 : Forces 13 101 15 [1,4,0,10,3,9,11,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step419086 : Forces 13 101 15 [1,4,14,10,3,9,11,0,7,0,6,2] [] Required := by
  refine priced 20 [(2,p 0x64c524a928389418420a),(1,p 0x3262924c841c420c)] ?_
  decide +kernel

theorem step438813 : Forces 13 101 16 [1,4,0,10,3,9,11,14,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step438814 : Forces 13 101 16 [1,4,15,10,3,9,11,14,7,0,6,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step438815 : Forces 13 101 16 [1,4,0,10,3,9,11,14,7,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step419087 : Forces 13 101 15 [1,4,0,10,3,9,11,14,7,0,6,2] [] Required := by
  refine splitGap ?_ step438813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419088 : Forces 13 101 15 [1,4,0,10,3,9,11,0,7,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step378452 : Forces 13 101 14 [1,4,0,10,3,9,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step419085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419087⟩, True.intro⟩, step419088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305491 : Forces 13 101 13 [1,4,0,10,3,9,11,0,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step378452
  decide +kernel

theorem step212748 : Forces 13 101 12 [1,4,0,10,3,9,11,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305491
  decide +kernel

theorem step419089 : Forces 13 101 15 [1,4,0,10,3,9,0,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step419090 : Forces 13 101 15 [1,4,14,10,3,9,0,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step438816 : Forces 13 101 16 [1,4,0,10,3,9,14,11,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step438817 : Forces 13 101 16 [1,4,15,10,3,9,14,11,7,0,6,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step438818 : Forces 13 101 16 [1,4,0,10,3,9,14,11,7,15,6,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step419091 : Forces 13 101 15 [1,4,0,10,3,9,14,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step438816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419092 : Forces 13 101 15 [1,4,0,10,3,9,0,11,7,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step378453 : Forces 13 101 14 [1,4,0,10,3,9,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step419089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419091⟩, True.intro⟩, True.intro⟩, step419092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305492 : Forces 13 101 13 [1,4,0,10,3,9,0,11,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step378453
  decide +kernel

theorem step212749 : Forces 13 101 12 [1,4,0,10,3,9,0,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305492
  decide +kernel

theorem step419093 : Forces 13 101 15 [1,4,0,10,3,9,0,0,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step419094 : Forces 13 101 15 [1,4,14,10,3,9,0,0,7,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419095 : Forces 13 101 15 [1,4,0,10,3,9,14,0,7,11,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step438819 : Forces 13 101 16 [1,4,0,10,3,9,0,14,7,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step438820 : Forces 13 101 16 [1,4,15,10,3,9,0,14,7,11,6,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step438821 : Forces 13 101 16 [1,4,0,10,3,9,15,14,7,11,6,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step419096 : Forces 13 101 15 [1,4,0,10,3,9,0,14,7,11,6,2] [] Required := by
  refine splitGap ?_ step438819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378454 : Forces 13 101 14 [1,4,0,10,3,9,0,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step419093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419095⟩, step419096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305493 : Forces 13 101 13 [1,4,0,10,3,9,0,0,7,11,6,2] [] Required := by
  refine advance 3 5 ?_ step378454
  decide +kernel

theorem step212750 : Forces 13 101 12 [1,4,0,10,3,9,0,0,7,11,6,2] [] Required := by
  refine advance 4 6 ?_ step305493
  decide +kernel

theorem step135906 : Forces 13 101 11 [1,4,0,10,3,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step212746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212748⟩, step212749⟩, True.intro⟩, step212750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212751 : Forces 13 101 12 [1,4,0,0,3,9,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step378455 : Forces 13 101 14 [1,4,11,0,3,9,10,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step378456 : Forces 13 101 14 [1,4,11,13,3,9,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step419097 : Forces 13 101 15 [1,4,11,0,3,9,10,13,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419098 : Forces 13 101 15 [1,4,11,14,3,9,10,13,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step419099 : Forces 13 101 15 [1,4,11,0,3,9,10,13,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step378457 : Forces 13 101 14 [1,4,11,0,3,9,10,13,7,0,6,2] [] Required := by
  refine splitGap ?_ step419097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378458 : Forces 13 101 14 [1,4,11,0,3,9,10,0,7,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step305494 : Forces 13 101 13 [1,4,11,0,3,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step378455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378456⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378457⟩, True.intro⟩, step378458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212752 : Forces 13 101 12 [1,4,11,0,3,9,10,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305494
  decide +kernel

theorem step378459 : Forces 13 101 14 [1,4,0,11,3,9,10,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step378460 : Forces 13 101 14 [1,4,13,11,3,9,10,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step378461 : Forces 13 101 14 [1,4,0,11,3,9,10,13,7,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step378462 : Forces 13 101 14 [1,4,0,11,3,9,10,0,7,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step305495 : Forces 13 101 13 [1,4,0,11,3,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step378459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378461⟩, True.intro⟩, step378462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212753 : Forces 13 101 12 [1,4,0,11,3,9,10,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305495
  decide +kernel

theorem step378463 : Forces 13 101 14 [1,4,0,0,3,9,10,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step378464 : Forces 13 101 14 [1,4,13,0,3,9,10,11,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step419100 : Forces 13 101 15 [1,4,0,13,3,9,10,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419101 : Forces 13 101 15 [1,4,14,13,3,9,10,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step419102 : Forces 13 101 15 [1,4,0,13,3,9,10,11,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step378465 : Forces 13 101 14 [1,4,0,13,3,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step419100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378466 : Forces 13 101 14 [1,4,0,0,3,9,10,11,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step305496 : Forces 13 101 13 [1,4,0,0,3,9,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step378463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378464⟩, step378465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212754 : Forces 13 101 12 [1,4,0,0,3,9,10,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305496
  decide +kernel

theorem step212755 : Forces 13 101 12 [1,4,0,0,3,9,10,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step135907 : Forces 13 101 11 [1,4,0,0,3,9,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step212751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212752⟩, step212753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212754⟩, True.intro⟩, step212755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212756 : Forces 13 101 12 [1,4,0,0,3,9,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step378467 : Forces 13 101 14 [1,4,11,0,3,9,0,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378468 : Forces 13 101 14 [1,4,11,13,3,9,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step419103 : Forces 13 101 15 [1,4,11,0,3,9,13,10,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419104 : Forces 13 101 15 [1,4,11,14,3,9,13,10,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step419105 : Forces 13 101 15 [1,4,11,0,3,9,13,10,7,14,6,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step378469 : Forces 13 101 14 [1,4,11,0,3,9,13,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step419103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419106 : Forces 13 101 15 [1,4,11,0,3,9,0,10,7,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419107 : Forces 13 101 15 [1,4,11,14,3,9,0,10,7,13,6,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step419108 : Forces 13 101 15 [1,4,11,0,3,9,14,10,7,13,6,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step378470 : Forces 13 101 14 [1,4,11,0,3,9,0,10,7,13,6,2] [] Required := by
  refine splitGap ?_ step419106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419107⟩, True.intro⟩, True.intro⟩, step419108⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305497 : Forces 13 101 13 [1,4,11,0,3,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step378467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378468⟩, True.intro⟩, True.intro⟩, step378469⟩, True.intro⟩, True.intro⟩, step378470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212757 : Forces 13 101 12 [1,4,11,0,3,9,0,10,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305497
  decide +kernel

theorem step378471 : Forces 13 101 14 [1,4,0,11,3,9,0,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step378472 : Forces 13 101 14 [1,4,13,11,3,9,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step378473 : Forces 13 101 14 [1,4,0,11,3,9,13,10,7,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step438822 : Forces 13 101 16 [1,4,0,11,3,9,0,10,7,13,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step438823 : Forces 13 101 16 [1,4,15,11,3,9,0,10,7,13,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step438824 : Forces 13 101 16 [1,4,0,11,3,9,15,10,7,13,6,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step419109 : Forces 13 101 15 [1,4,0,11,3,9,0,10,7,13,6,2] [] Required := by
  refine splitGap ?_ step438822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378474 : Forces 13 101 14 [1,4,0,11,3,9,0,10,7,13,6,2] [] Required := by
  refine advance 3 5 ?_ step419109
  decide +kernel

theorem step305498 : Forces 13 101 13 [1,4,0,11,3,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step378471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378473⟩, True.intro⟩, True.intro⟩, step378474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212758 : Forces 13 101 12 [1,4,0,11,3,9,0,10,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305498
  decide +kernel

theorem step378475 : Forces 13 101 14 [1,4,0,0,3,9,11,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step378476 : Forces 13 101 14 [1,4,13,0,3,9,11,10,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step419110 : Forces 13 101 15 [1,4,0,13,3,9,11,10,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419111 : Forces 13 101 15 [1,4,14,13,3,9,11,10,7,0,6,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step419112 : Forces 13 101 15 [1,4,0,13,3,9,11,10,7,14,6,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step378477 : Forces 13 101 14 [1,4,0,13,3,9,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step419110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378478 : Forces 13 101 14 [1,4,0,0,3,9,11,10,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step305499 : Forces 13 101 13 [1,4,0,0,3,9,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step378475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378476⟩, step378477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212759 : Forces 13 101 12 [1,4,0,0,3,9,11,10,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step305499
  decide +kernel

theorem step212760 : Forces 13 101 12 [1,4,0,0,3,9,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step135908 : Forces 13 101 11 [1,4,0,0,3,9,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step212756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212757⟩, step212758⟩, True.intro⟩, True.intro⟩, step212759⟩, True.intro⟩, True.intro⟩, step212760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212761 : Forces 13 101 12 [1,4,0,0,3,9,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step212762 : Forces 13 101 12 [1,4,11,0,3,9,0,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step212763 : Forces 13 101 12 [1,4,0,11,3,9,0,0,7,10,6,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step212764 : Forces 13 101 12 [1,4,0,0,3,9,11,0,7,10,6,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step212765 : Forces 13 101 12 [1,4,0,0,3,9,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step135909 : Forces 13 101 11 [1,4,0,0,3,9,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step212761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212762⟩, step212763⟩, True.intro⟩, True.intro⟩, step212764⟩, step212765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75867 : Forces 13 101 10 [1,4,0,0,3,9,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step135904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135905⟩, step135906⟩, True.intro⟩, True.intro⟩, step135907⟩, step135908⟩, True.intro⟩, step135909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135910 : Forces 13 101 11 [1,4,0,0,3,0,9,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212766 : Forces 13 101 12 [1,4,10,0,3,0,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212767 : Forces 13 101 12 [1,4,10,11,3,0,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step212768 : Forces 13 101 12 [1,4,10,0,3,11,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step305500 : Forces 13 101 13 [1,4,10,0,3,0,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305501 : Forces 13 101 13 [1,4,10,12,3,0,9,11,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step305502 : Forces 13 101 13 [1,4,10,0,3,12,9,11,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step305503 : Forces 13 101 13 [1,4,10,0,3,0,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step212769 : Forces 13 101 12 [1,4,10,0,3,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step305500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305501⟩, True.intro⟩, step305502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305504 : Forces 13 101 13 [1,4,10,0,3,0,9,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step305505 : Forces 13 101 13 [1,4,10,12,3,0,9,0,7,11,6,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step305506 : Forces 13 101 13 [1,4,10,0,3,12,9,0,7,11,6,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step305507 : Forces 13 101 13 [1,4,10,0,3,0,9,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step212770 : Forces 13 101 12 [1,4,10,0,3,0,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step305504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305505⟩, True.intro⟩, step305506⟩, True.intro⟩, step305507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135911 : Forces 13 101 11 [1,4,10,0,3,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step212766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212767⟩, True.intro⟩, step212768⟩, True.intro⟩, step212769⟩, True.intro⟩, step212770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212771 : Forces 13 101 12 [1,4,0,10,3,0,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step212772 : Forces 13 101 12 [1,4,11,10,3,0,9,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step305508 : Forces 13 101 13 [1,4,0,10,3,11,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step305509 : Forces 13 101 13 [1,4,12,10,3,11,9,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step438825 : Forces 13 101 16 [1,4,0,10,3,11,9,12,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step438826 : Forces 13 101 16 [1,4,15,10,3,11,9,12,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step438827 : Forces 13 101 16 [1,4,0,10,3,11,9,12,7,15,6,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step419113 : Forces 13 101 15 [1,4,0,10,3,11,9,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step438825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378479 : Forces 13 101 14 [1,4,0,10,3,11,9,12,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step419113
  decide +kernel

theorem step305510 : Forces 13 101 13 [1,4,0,10,3,11,9,12,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step378479
  decide +kernel

theorem step305511 : Forces 13 101 13 [1,4,0,10,3,11,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step212773 : Forces 13 101 12 [1,4,0,10,3,11,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step305508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305510⟩, True.intro⟩, step305511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305512 : Forces 13 101 13 [1,4,0,10,3,0,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step305513 : Forces 13 101 13 [1,4,12,10,3,0,9,11,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step419114 : Forces 13 101 15 [1,4,0,10,3,12,9,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419115 : Forces 13 101 15 [1,4,14,10,3,12,9,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step419116 : Forces 13 101 15 [1,4,0,10,3,12,9,11,7,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step378480 : Forces 13 101 14 [1,4,0,10,3,12,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step419114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305514 : Forces 13 101 13 [1,4,0,10,3,12,9,11,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step378480
  decide +kernel

theorem step305515 : Forces 13 101 13 [1,4,0,10,3,0,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step212774 : Forces 13 101 12 [1,4,0,10,3,0,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step305512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305513⟩, True.intro⟩, True.intro⟩, step305514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305516 : Forces 13 101 13 [1,4,0,10,3,0,9,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305517 : Forces 13 101 13 [1,4,12,10,3,0,9,0,7,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step305518 : Forces 13 101 13 [1,4,0,10,3,12,9,0,7,11,6,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step305519 : Forces 13 101 13 [1,4,0,10,3,0,9,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step212775 : Forces 13 101 12 [1,4,0,10,3,0,9,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step305516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305517⟩, True.intro⟩, True.intro⟩, step305518⟩, True.intro⟩, step305519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135912 : Forces 13 101 11 [1,4,0,10,3,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step212771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212772⟩, True.intro⟩, True.intro⟩, step212773⟩, True.intro⟩, step212774⟩, True.intro⟩, step212775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212776 : Forces 13 101 12 [1,4,0,0,3,10,9,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step305520 : Forces 13 101 13 [1,4,11,0,3,10,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step305521 : Forces 13 101 13 [1,4,11,12,3,10,9,0,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step305522 : Forces 13 101 13 [1,4,11,0,3,10,9,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step305523 : Forces 13 101 13 [1,4,11,0,3,10,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step212777 : Forces 13 101 12 [1,4,11,0,3,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step305520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305522⟩, True.intro⟩, step305523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305524 : Forces 13 101 13 [1,4,0,11,3,10,9,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step305525 : Forces 13 101 13 [1,4,12,11,3,10,9,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step305526 : Forces 13 101 13 [1,4,0,11,3,10,9,12,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step305527 : Forces 13 101 13 [1,4,0,11,3,10,9,0,7,12,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step212778 : Forces 13 101 12 [1,4,0,11,3,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step305524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305526⟩, True.intro⟩, step305527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305528 : Forces 13 101 13 [1,4,0,0,3,10,9,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step419117 : Forces 13 101 15 [1,4,12,0,3,10,9,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step419118 : Forces 13 101 15 [1,4,12,14,3,10,9,11,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step419119 : Forces 13 101 15 [1,4,12,0,3,10,9,11,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step378481 : Forces 13 101 14 [1,4,12,0,3,10,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step419117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305529 : Forces 13 101 13 [1,4,12,0,3,10,9,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step378481
  decide +kernel

theorem step419120 : Forces 13 101 15 [1,4,0,12,3,10,9,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419121 : Forces 13 101 15 [1,4,14,12,3,10,9,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step419122 : Forces 13 101 15 [1,4,0,12,3,10,9,11,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step378482 : Forces 13 101 14 [1,4,0,12,3,10,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step419120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305530 : Forces 13 101 13 [1,4,0,12,3,10,9,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step378482
  decide +kernel

theorem step305531 : Forces 13 101 13 [1,4,0,0,3,10,9,11,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step212779 : Forces 13 101 12 [1,4,0,0,3,10,9,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step305528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305529⟩, step305530⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212780 : Forces 13 101 12 [1,4,0,0,3,10,9,0,7,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step135913 : Forces 13 101 11 [1,4,0,0,3,10,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step212776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212777⟩, step212778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212779⟩, True.intro⟩, step212780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212781 : Forces 13 101 12 [1,4,0,0,3,0,9,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step305532 : Forces 13 101 13 [1,4,11,0,3,0,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305533 : Forces 13 101 13 [1,4,11,12,3,0,9,10,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step305534 : Forces 13 101 13 [1,4,11,0,3,12,9,10,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step305535 : Forces 13 101 13 [1,4,11,0,3,0,9,10,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step212782 : Forces 13 101 12 [1,4,11,0,3,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step305532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305533⟩, True.intro⟩, step305534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305536 : Forces 13 101 13 [1,4,0,11,3,0,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step305537 : Forces 13 101 13 [1,4,12,11,3,0,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step305538 : Forces 13 101 13 [1,4,0,11,3,12,9,10,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step305539 : Forces 13 101 13 [1,4,0,11,3,0,9,10,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step212783 : Forces 13 101 12 [1,4,0,11,3,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step305536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305537⟩, True.intro⟩, True.intro⟩, step305538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305540 : Forces 13 101 13 [1,4,0,0,3,11,9,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step305541 : Forces 13 101 13 [1,4,12,0,3,11,9,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step305542 : Forces 13 101 13 [1,4,0,12,3,11,9,10,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step305543 : Forces 13 101 13 [1,4,0,0,3,11,9,10,7,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step212784 : Forces 13 101 12 [1,4,0,0,3,11,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step305540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305541⟩, step305542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212785 : Forces 13 101 12 [1,4,0,0,3,0,9,10,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step135914 : Forces 13 101 11 [1,4,0,0,3,0,9,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step212781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212782⟩, step212783⟩, True.intro⟩, step212784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212786 : Forces 13 101 12 [1,4,0,0,3,0,9,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212787 : Forces 13 101 12 [1,4,11,0,3,0,9,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step305544 : Forces 13 101 13 [1,4,0,11,3,0,9,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305545 : Forces 13 101 13 [1,4,12,11,3,0,9,0,7,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step378483 : Forces 13 101 14 [1,4,0,11,3,12,9,0,7,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step378484 : Forces 13 101 14 [1,4,13,11,3,12,9,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step450939 : Forces 13 101 20 [1,4,0,11,3,12,9,13,7,10,6,2] [19] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450940 : Forces 13 101 20 [1,4,19,11,3,12,9,13,7,10,6,2] [] Required := by
  refine collision 1 3 8 11 23 ?_
  decide +kernel

theorem step450682 : Forces 13 101 19 [1,4,0,11,3,12,9,13,7,10,6,2] [] Required := by
  refine splitGap ?_ step450939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450940⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449945 : Forces 13 101 18 [1,4,0,11,3,12,9,13,7,10,6,2] [] Required := by
  refine advance 9 12 ?_ step450682
  decide +kernel

theorem step446842 : Forces 13 101 17 [1,4,0,11,3,12,9,13,7,10,6,2] [] Required := by
  refine advance 8 10 ?_ step449945
  decide +kernel

theorem step438828 : Forces 13 101 16 [1,4,0,11,3,12,9,13,7,10,6,2] [] Required := by
  refine advance 9 11 ?_ step446842
  decide +kernel

theorem step419123 : Forces 13 101 15 [1,4,0,11,3,12,9,13,7,10,6,2] [] Required := by
  refine advance 4 6 ?_ step438828
  decide +kernel

theorem step378485 : Forces 13 101 14 [1,4,0,11,3,12,9,13,7,10,6,2] [] Required := by
  refine advance 3 5 ?_ step419123
  decide +kernel

theorem step305546 : Forces 13 101 13 [1,4,0,11,3,12,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step378483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378486 : Forces 13 101 14 [1,4,0,11,3,0,9,12,7,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step378487 : Forces 13 101 14 [1,4,13,11,3,0,9,12,7,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step378488 : Forces 13 101 14 [1,4,0,11,3,13,9,12,7,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step305547 : Forces 13 101 13 [1,4,0,11,3,0,9,12,7,10,6,2] [] Required := by
  refine splitGap ?_ step378486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378487⟩, True.intro⟩, True.intro⟩, step378488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212788 : Forces 13 101 12 [1,4,0,11,3,0,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step305544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305545⟩, True.intro⟩, True.intro⟩, step305546⟩, True.intro⟩, step305547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212789 : Forces 13 101 12 [1,4,0,0,3,11,9,0,7,10,6,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step212790 : Forces 13 101 12 [1,4,0,0,3,0,9,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step135915 : Forces 13 101 11 [1,4,0,0,3,0,9,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step212786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212787⟩, step212788⟩, True.intro⟩, step212789⟩, True.intro⟩, step212790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75868 : Forces 13 101 10 [1,4,0,0,3,0,9,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step135910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135911⟩, step135912⟩, True.intro⟩, step135913⟩, True.intro⟩, step135914⟩, True.intro⟩, step135915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135916 : Forces 13 101 11 [1,4,0,0,3,0,0,9,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step212791 : Forces 13 101 12 [1,4,10,0,3,0,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step212792 : Forces 13 101 12 [1,4,10,11,3,0,0,9,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step212793 : Forces 13 101 12 [1,4,10,0,3,11,0,9,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step305548 : Forces 13 101 13 [1,4,10,0,3,0,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305549 : Forces 13 101 13 [1,4,10,12,3,0,11,9,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step305550 : Forces 13 101 13 [1,4,10,0,3,12,11,9,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step305551 : Forces 13 101 13 [1,4,10,0,3,0,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step212794 : Forces 13 101 12 [1,4,10,0,3,0,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step305548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305549⟩, True.intro⟩, step305550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212795 : Forces 13 101 12 [1,4,10,0,3,0,0,9,7,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x113463142908)] ?_
  decide +kernel

theorem step135917 : Forces 13 101 11 [1,4,10,0,3,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step212791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212792⟩, True.intro⟩, step212793⟩, step212794⟩, True.intro⟩, True.intro⟩, step212795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212796 : Forces 13 101 12 [1,4,0,10,3,0,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step212797 : Forces 13 101 12 [1,4,11,10,3,0,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step305552 : Forces 13 101 13 [1,4,0,10,3,11,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step305553 : Forces 13 101 13 [1,4,12,10,3,11,0,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step438829 : Forces 13 101 16 [1,4,0,10,3,11,12,9,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step438830 : Forces 13 101 16 [1,4,15,10,3,11,12,9,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step438831 : Forces 13 101 16 [1,4,0,10,3,11,12,9,7,15,6,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step419124 : Forces 13 101 15 [1,4,0,10,3,11,12,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step438829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378489 : Forces 13 101 14 [1,4,0,10,3,11,12,9,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step419124
  decide +kernel

theorem step305554 : Forces 13 101 13 [1,4,0,10,3,11,12,9,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step378489
  decide +kernel

theorem step438832 : Forces 13 101 16 [1,4,0,10,3,11,0,9,7,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step438833 : Forces 13 101 16 [1,4,15,10,3,11,0,9,7,12,6,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step438834 : Forces 13 101 16 [1,4,0,10,3,11,15,9,7,12,6,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step419125 : Forces 13 101 15 [1,4,0,10,3,11,0,9,7,12,6,2] [] Required := by
  refine splitGap ?_ step438832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378490 : Forces 13 101 14 [1,4,0,10,3,11,0,9,7,12,6,2] [] Required := by
  refine advance 4 6 ?_ step419125
  decide +kernel

theorem step305555 : Forces 13 101 13 [1,4,0,10,3,11,0,9,7,12,6,2] [] Required := by
  refine advance 3 5 ?_ step378490
  decide +kernel

theorem step212798 : Forces 13 101 12 [1,4,0,10,3,11,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step305552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305554⟩, True.intro⟩, True.intro⟩, step305555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305556 : Forces 13 101 13 [1,4,0,10,3,0,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step305557 : Forces 13 101 13 [1,4,12,10,3,0,11,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step419126 : Forces 13 101 15 [1,4,0,10,3,12,11,9,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419127 : Forces 13 101 15 [1,4,14,10,3,12,11,9,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step419128 : Forces 13 101 15 [1,4,0,10,3,12,11,9,7,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step378491 : Forces 13 101 14 [1,4,0,10,3,12,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step419126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305558 : Forces 13 101 13 [1,4,0,10,3,12,11,9,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step378491
  decide +kernel

theorem step305559 : Forces 13 101 13 [1,4,0,10,3,0,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step212799 : Forces 13 101 12 [1,4,0,10,3,0,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step305556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305557⟩, True.intro⟩, True.intro⟩, step305558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305560 : Forces 13 101 13 [1,4,0,10,3,0,0,9,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step305561 : Forces 13 101 13 [1,4,12,10,3,0,0,9,7,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step419129 : Forces 13 101 15 [1,4,0,10,3,12,0,9,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step419130 : Forces 13 101 15 [1,4,14,10,3,12,0,9,7,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419131 : Forces 13 101 15 [1,4,0,10,3,12,14,9,7,11,6,2] [] Required := by
  refine collision 5 7 8 12 26 ?_
  decide +kernel

theorem step378492 : Forces 13 101 14 [1,4,0,10,3,12,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step419129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419130⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305562 : Forces 13 101 13 [1,4,0,10,3,12,0,9,7,11,6,2] [] Required := by
  refine advance 3 5 ?_ step378492
  decide +kernel

theorem step419132 : Forces 13 101 15 [1,4,0,10,3,0,12,9,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step419133 : Forces 13 101 15 [1,4,14,10,3,0,12,9,7,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419134 : Forces 13 101 15 [1,4,0,10,3,14,12,9,7,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step378493 : Forces 13 101 14 [1,4,0,10,3,0,12,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step419132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419133⟩, True.intro⟩, True.intro⟩, step419134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305563 : Forces 13 101 13 [1,4,0,10,3,0,12,9,7,11,6,2] [] Required := by
  refine advance 3 5 ?_ step378493
  decide +kernel

theorem step212800 : Forces 13 101 12 [1,4,0,10,3,0,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step305560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305561⟩, True.intro⟩, True.intro⟩, step305562⟩, step305563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135918 : Forces 13 101 11 [1,4,0,10,3,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step212796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212797⟩, True.intro⟩, True.intro⟩, step212798⟩, step212799⟩, True.intro⟩, True.intro⟩, step212800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212801 : Forces 13 101 12 [1,4,0,0,3,10,0,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step212802 : Forces 13 101 12 [1,4,11,0,3,10,0,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step305564 : Forces 13 101 13 [1,4,0,11,3,10,0,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step305565 : Forces 13 101 13 [1,4,12,11,3,10,0,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step438835 : Forces 13 101 16 [1,4,0,11,3,10,12,9,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step438836 : Forces 13 101 16 [1,4,15,11,3,10,12,9,7,0,6,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step438837 : Forces 13 101 16 [1,4,0,11,3,10,12,9,7,15,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step419135 : Forces 13 101 15 [1,4,0,11,3,10,12,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step438835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378494 : Forces 13 101 14 [1,4,0,11,3,10,12,9,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step419135
  decide +kernel

theorem step305566 : Forces 13 101 13 [1,4,0,11,3,10,12,9,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step378494
  decide +kernel

theorem step438838 : Forces 13 101 16 [1,4,0,11,3,10,0,9,7,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step438839 : Forces 13 101 16 [1,4,15,11,3,10,0,9,7,12,6,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step438840 : Forces 13 101 16 [1,4,0,11,3,10,15,9,7,12,6,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step419136 : Forces 13 101 15 [1,4,0,11,3,10,0,9,7,12,6,2] [] Required := by
  refine splitGap ?_ step438838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438839⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378495 : Forces 13 101 14 [1,4,0,11,3,10,0,9,7,12,6,2] [] Required := by
  refine advance 3 5 ?_ step419136
  decide +kernel

theorem step305567 : Forces 13 101 13 [1,4,0,11,3,10,0,9,7,12,6,2] [] Required := by
  refine advance 4 6 ?_ step378495
  decide +kernel

theorem step212803 : Forces 13 101 12 [1,4,0,11,3,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step305564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305566⟩, True.intro⟩, True.intro⟩, step305567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305568 : Forces 13 101 13 [1,4,0,0,3,10,11,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step305569 : Forces 13 101 13 [1,4,12,0,3,10,11,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step419137 : Forces 13 101 15 [1,4,0,12,3,10,11,9,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419138 : Forces 13 101 15 [1,4,14,12,3,10,11,9,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step419139 : Forces 13 101 15 [1,4,0,12,3,10,11,9,7,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step378496 : Forces 13 101 14 [1,4,0,12,3,10,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step419137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305570 : Forces 13 101 13 [1,4,0,12,3,10,11,9,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step378496
  decide +kernel

theorem step305571 : Forces 13 101 13 [1,4,0,0,3,10,11,9,7,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step212804 : Forces 13 101 12 [1,4,0,0,3,10,11,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step305568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305569⟩, step305570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305572 : Forces 13 101 13 [1,4,0,0,3,10,0,9,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step305573 : Forces 13 101 13 [1,4,12,0,3,10,0,9,7,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step419140 : Forces 13 101 15 [1,4,0,12,3,10,0,9,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step419141 : Forces 13 101 15 [1,4,14,12,3,10,0,9,7,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419142 : Forces 13 101 15 [1,4,0,12,3,10,14,9,7,11,6,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step378497 : Forces 13 101 14 [1,4,0,12,3,10,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step419140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305574 : Forces 13 101 13 [1,4,0,12,3,10,0,9,7,11,6,2] [] Required := by
  refine advance 4 6 ?_ step378497
  decide +kernel

theorem step305575 : Forces 13 101 13 [1,4,0,0,3,10,12,9,7,11,6,2] [] Required := by
  refine priced 3 [(1,p 0xd1c318818c2)] ?_
  decide +kernel

theorem step212805 : Forces 13 101 12 [1,4,0,0,3,10,0,9,7,11,6,2] [] Required := by
  refine splitGap ?_ step305572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305573⟩, step305574⟩, True.intro⟩, True.intro⟩, step305575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135919 : Forces 13 101 11 [1,4,0,0,3,10,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step212801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212802⟩, step212803⟩, True.intro⟩, True.intro⟩, step212804⟩, True.intro⟩, True.intro⟩, step212805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212806 : Forces 13 101 12 [1,4,0,0,3,0,10,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step212807 : Forces 13 101 12 [1,4,11,0,3,0,10,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step305576 : Forces 13 101 13 [1,4,0,11,3,0,10,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step305577 : Forces 13 101 13 [1,4,12,11,3,0,10,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step305578 : Forces 13 101 13 [1,4,0,11,3,12,10,9,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step305579 : Forces 13 101 13 [1,4,0,11,3,0,10,9,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step212808 : Forces 13 101 12 [1,4,0,11,3,0,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step305576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305577⟩, True.intro⟩, True.intro⟩, step305578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305580 : Forces 13 101 13 [1,4,0,0,3,11,10,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step305581 : Forces 13 101 13 [1,4,12,0,3,11,10,9,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step305582 : Forces 13 101 13 [1,4,0,12,3,11,10,9,7,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step305583 : Forces 13 101 13 [1,4,0,0,3,11,10,9,7,12,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step212809 : Forces 13 101 12 [1,4,0,0,3,11,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step305580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305581⟩, step305582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212810 : Forces 13 101 12 [1,4,0,0,3,0,10,9,7,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step135920 : Forces 13 101 11 [1,4,0,0,3,0,10,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step212806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212807⟩, step212808⟩, True.intro⟩, step212809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135921 : Forces 13 101 11 [1,4,0,0,3,0,0,9,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step75869 : Forces 13 101 10 [1,4,0,0,3,0,0,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step135916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135917⟩, step135918⟩, True.intro⟩, step135919⟩, step135920⟩, True.intro⟩, True.intro⟩, step135921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135922 : Forces 13 101 11 [1,4,0,0,3,0,0,0,7,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step135923 : Forces 13 101 11 [1,4,10,0,3,0,0,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step212811 : Forces 13 101 12 [1,4,0,10,3,0,0,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step212812 : Forces 13 101 12 [1,4,11,10,3,0,0,0,7,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step212813 : Forces 13 101 12 [1,4,0,10,3,11,0,0,7,9,6,2] [] Required := by
  refine collision 3 6 8 12 24 ?_
  decide +kernel

theorem step305584 : Forces 13 101 13 [1,4,0,10,3,0,11,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305585 : Forces 13 101 13 [1,4,12,10,3,0,11,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305586 : Forces 13 101 13 [1,4,0,10,3,12,11,0,7,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step419143 : Forces 13 101 15 [1,4,0,10,3,0,11,12,7,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step419144 : Forces 13 101 15 [1,4,14,10,3,0,11,12,7,9,6,2] [] Required := by
  refine collision 2 4 8 12 24 ?_
  decide +kernel

theorem step419145 : Forces 13 101 15 [1,4,0,10,3,14,11,12,7,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step378498 : Forces 13 101 14 [1,4,0,10,3,0,11,12,7,9,6,2] [] Required := by
  refine splitGap ?_ step419143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419144⟩, True.intro⟩, True.intro⟩, step419145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305587 : Forces 13 101 13 [1,4,0,10,3,0,11,12,7,9,6,2] [] Required := by
  refine advance 3 5 ?_ step378498
  decide +kernel

theorem step212814 : Forces 13 101 12 [1,4,0,10,3,0,11,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step305584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305585⟩, True.intro⟩, True.intro⟩, step305586⟩, True.intro⟩, step305587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305588 : Forces 13 101 13 [1,4,0,10,3,0,0,11,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step305589 : Forces 13 101 13 [1,4,12,10,3,0,0,11,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305590 : Forces 13 101 13 [1,4,0,10,3,12,0,11,7,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step419146 : Forces 13 101 15 [1,4,0,10,3,0,12,11,7,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step419147 : Forces 13 101 15 [1,4,14,10,3,0,12,11,7,9,6,2] [] Required := by
  refine collision 2 4 8 12 24 ?_
  decide +kernel

theorem step419148 : Forces 13 101 15 [1,4,0,10,3,14,12,11,7,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step378499 : Forces 13 101 14 [1,4,0,10,3,0,12,11,7,9,6,2] [] Required := by
  refine splitGap ?_ step419146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419147⟩, True.intro⟩, True.intro⟩, step419148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305591 : Forces 13 101 13 [1,4,0,10,3,0,12,11,7,9,6,2] [] Required := by
  refine advance 3 5 ?_ step378499
  decide +kernel

theorem step212815 : Forces 13 101 12 [1,4,0,10,3,0,0,11,7,9,6,2] [] Required := by
  refine splitGap ?_ step305588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305589⟩, True.intro⟩, True.intro⟩, step305590⟩, step305591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135924 : Forces 13 101 11 [1,4,0,10,3,0,0,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step212811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212812⟩, True.intro⟩, True.intro⟩, step212813⟩, step212814⟩, step212815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135925 : Forces 13 101 11 [1,4,0,0,3,10,0,0,7,9,6,2] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step212816 : Forces 13 101 12 [1,4,0,0,3,0,10,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212817 : Forces 13 101 12 [1,4,11,0,3,0,10,0,7,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step305592 : Forces 13 101 13 [1,4,0,11,3,0,10,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305593 : Forces 13 101 13 [1,4,12,11,3,0,10,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305594 : Forces 13 101 13 [1,4,0,11,3,12,10,0,7,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step305595 : Forces 13 101 13 [1,4,0,11,3,0,10,12,7,9,6,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step212818 : Forces 13 101 12 [1,4,0,11,3,0,10,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step305592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305593⟩, True.intro⟩, True.intro⟩, step305594⟩, True.intro⟩, step305595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212819 : Forces 13 101 12 [1,4,0,0,3,11,10,0,7,9,6,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step305596 : Forces 13 101 13 [1,4,0,0,3,0,10,11,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step305597 : Forces 13 101 13 [1,4,12,0,3,0,10,11,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305598 : Forces 13 101 13 [1,4,0,12,3,0,10,11,7,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step305599 : Forces 13 101 13 [1,4,0,0,3,12,10,11,7,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step212820 : Forces 13 101 12 [1,4,0,0,3,0,10,11,7,9,6,2] [] Required := by
  refine splitGap ?_ step305596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305597⟩, step305598⟩, True.intro⟩, step305599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135926 : Forces 13 101 11 [1,4,0,0,3,0,10,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step212816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212817⟩, step212818⟩, True.intro⟩, step212819⟩, True.intro⟩, step212820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135927 : Forces 13 101 11 [1,4,0,0,3,0,0,10,7,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step75870 : Forces 13 101 10 [1,4,0,0,3,0,0,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step135922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135923⟩, step135924⟩, True.intro⟩, step135925⟩, step135926⟩, step135927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
