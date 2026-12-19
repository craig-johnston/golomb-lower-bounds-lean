import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40782 : Forces 13 101 9 [1,4,0,0,6,0,0,0,0,3,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step40783 : Forces 13 101 9 [1,4,8,0,6,0,0,0,0,3,7,2] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step40784 : Forces 13 101 9 [1,4,0,8,6,0,0,0,0,3,7,2] [] Required := by
  refine priced 10002 [(417,p 0x1965544731439882c518828c2),(833,p 0x195513c731431882c418820c2),(417,p 0x5513c631818c6),(2500,p 0x89e318c)] ?_
  decide +kernel

theorem step40785 : Forces 13 101 9 [1,4,0,0,6,8,0,0,0,3,7,2] [] Required := by
  refine priced 4 [(1,p 0xaa278e730b1c318818c2),(1,p 0x5511ce71218c6),(1,p 0x44739c2108)] ?_
  decide +kernel

theorem step224641 : Forces 13 101 12 [1,4,0,0,6,0,8,0,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step224642 : Forces 13 101 12 [1,4,11,0,6,0,8,0,0,3,7,2] [] Required := by
  refine priced 2 [(1,p 0xaa2420e3463142108)] ?_
  decide +kernel

theorem step224643 : Forces 13 101 12 [1,4,0,11,6,0,8,0,0,3,7,2] [] Required := by
  refine priced 4 [(1,p 0x55121071e318a1c318818c2),(1,p 0xa90840631818c6),(1,p 0x4210)] ?_
  decide +kernel

theorem step224644 : Forces 13 101 12 [1,4,0,0,6,11,8,0,0,3,7,2] [] Required := by
  refine priced 9 [(1,p 0x32990838b1c318818c2),(2,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step387057 : Forces 13 101 14 [1,4,0,0,6,0,8,11,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step387058 : Forces 13 101 14 [1,4,13,0,6,0,8,11,0,3,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x2e4a503c63142908),(1666,p 0x52523c63142908)] ?_
  decide +kernel

theorem step387059 : Forces 13 101 14 [1,4,0,13,6,0,8,11,0,3,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step387060 : Forces 13 101 14 [1,4,0,0,6,13,8,11,0,3,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step387061 : Forces 13 101 14 [1,4,0,0,6,0,8,11,13,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step318063 : Forces 13 101 13 [1,4,0,0,6,0,8,11,0,3,7,2] [] Required := by
  refine splitGap ?_ step387057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387058⟩, step387059⟩, True.intro⟩, step387060⟩, True.intro⟩, True.intro⟩, step387061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224645 : Forces 13 101 12 [1,4,0,0,6,0,8,11,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318063
  decide +kernel

theorem step224646 : Forces 13 101 12 [1,4,0,0,6,0,8,0,11,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step145857 : Forces 13 101 11 [1,4,0,0,6,0,8,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step224641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224642⟩, step224643⟩, True.intro⟩, step224644⟩, True.intro⟩, step224645⟩, step224646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84723 : Forces 13 101 10 [1,4,0,0,6,0,8,0,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step145857
  decide +kernel

theorem step40786 : Forces 13 101 9 [1,4,0,0,6,0,8,0,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step84723
  decide +kernel

theorem step224647 : Forces 13 101 12 [1,4,0,0,6,0,0,8,0,3,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step224648 : Forces 13 101 12 [1,4,11,0,6,0,0,8,0,3,7,2] [] Required := by
  refine priced 5 [(1,p 0x2a4a5044d18c5162106),(1,p 0x14948f3463142108),(1,p 0x3c63182108)] ?_
  decide +kernel

theorem step387062 : Forces 13 101 14 [1,4,0,11,6,0,0,8,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step387063 : Forces 13 101 14 [1,4,13,11,6,0,0,8,0,3,7,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step423789 : Forces 13 101 15 [1,4,0,11,6,13,0,8,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423790 : Forces 13 101 15 [1,4,14,11,6,13,0,8,0,3,7,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step440962 : Forces 13 101 16 [1,4,0,11,6,13,14,8,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440963 : Forces 13 101 16 [1,4,15,11,6,13,14,8,0,3,7,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step440964 : Forces 13 101 16 [1,4,0,11,6,13,14,8,15,3,7,2] [] Required := by
  refine collision 5 7 8 12 27 ?_
  decide +kernel

theorem step423791 : Forces 13 101 15 [1,4,0,11,6,13,14,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step440962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423792 : Forces 13 101 15 [1,4,0,11,6,13,0,8,14,3,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step387064 : Forces 13 101 14 [1,4,0,11,6,13,0,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step423789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423791⟩, True.intro⟩, step423792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423793 : Forces 13 101 15 [1,4,0,11,6,0,13,8,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423794 : Forces 13 101 15 [1,4,14,11,6,0,13,8,0,3,7,2] [] Required := by
  refine priced 2 [(1,p 0x29291a318a)] ?_
  decide +kernel

theorem step440965 : Forces 13 101 16 [1,4,0,11,6,14,13,8,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440966 : Forces 13 101 16 [1,4,15,11,6,14,13,8,0,3,7,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step440967 : Forces 13 101 16 [1,4,0,11,6,14,13,8,15,3,7,2] [] Required := by
  refine collision 5 7 8 12 27 ?_
  decide +kernel

theorem step423795 : Forces 13 101 15 [1,4,0,11,6,14,13,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step440965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423796 : Forces 13 101 15 [1,4,0,11,6,0,13,8,14,3,7,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step387065 : Forces 13 101 14 [1,4,0,11,6,0,13,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step423793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423794⟩, True.intro⟩, True.intro⟩, step423795⟩, True.intro⟩, True.intro⟩, step423796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387066 : Forces 13 101 14 [1,4,0,11,6,0,0,8,13,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step318064 : Forces 13 101 13 [1,4,0,11,6,0,0,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step387062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387063⟩, True.intro⟩, True.intro⟩, step387064⟩, step387065⟩, True.intro⟩, step387066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224649 : Forces 13 101 12 [1,4,0,11,6,0,0,8,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318064
  decide +kernel

theorem step387067 : Forces 13 101 14 [1,4,0,0,6,11,0,8,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step387068 : Forces 13 101 14 [1,4,13,0,6,11,0,8,0,3,7,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step423797 : Forces 13 101 15 [1,4,0,13,6,11,0,8,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423798 : Forces 13 101 15 [1,4,14,13,6,11,0,8,0,3,7,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step440968 : Forces 13 101 16 [1,4,0,13,6,11,14,8,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440969 : Forces 13 101 16 [1,4,15,13,6,11,14,8,0,3,7,2] [] Required := by
  refine collision 0 4 5 8 33 ?_
  decide +kernel

theorem step440970 : Forces 13 101 16 [1,4,0,13,6,11,14,8,15,3,7,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step423799 : Forces 13 101 15 [1,4,0,13,6,11,14,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step440968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440970⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423800 : Forces 13 101 15 [1,4,0,13,6,11,0,8,14,3,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step387069 : Forces 13 101 14 [1,4,0,13,6,11,0,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step423797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423799⟩, True.intro⟩, step423800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423801 : Forces 13 101 15 [1,4,0,0,6,11,13,8,0,3,7,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step423802 : Forces 13 101 15 [1,4,14,0,6,11,13,8,0,3,7,2] [] Required := by
  refine priced 2 [(1,p 0xa4a42908)] ?_
  decide +kernel

theorem step440971 : Forces 13 101 16 [1,4,0,14,6,11,13,8,0,3,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440972 : Forces 13 101 16 [1,4,15,14,6,11,13,8,0,3,7,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step448090 : Forces 13 101 17 [1,4,0,14,6,11,13,8,15,3,7,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step448091 : Forces 13 101 17 [1,4,16,14,6,11,13,8,15,3,7,2] [] Required := by
  refine collision 0 4 7 12 35 ?_
  decide +kernel

theorem step440973 : Forces 13 101 16 [1,4,0,14,6,11,13,8,15,3,7,2] [] Required := by
  refine splitGap ?_ step448090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423803 : Forces 13 101 15 [1,4,0,14,6,11,13,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step440971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423804 : Forces 13 101 15 [1,4,0,0,6,11,13,8,14,3,7,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step387070 : Forces 13 101 14 [1,4,0,0,6,11,13,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step423801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423802⟩, step423803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387071 : Forces 13 101 14 [1,4,0,0,6,11,0,8,13,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step318065 : Forces 13 101 13 [1,4,0,0,6,11,0,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step387067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387068⟩, step387069⟩, True.intro⟩, True.intro⟩, step387070⟩, True.intro⟩, step387071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224650 : Forces 13 101 12 [1,4,0,0,6,11,0,8,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318065
  decide +kernel

theorem step387072 : Forces 13 101 14 [1,4,0,0,6,0,11,8,0,3,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step387073 : Forces 13 101 14 [1,4,13,0,6,0,11,8,0,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a503463142908)] ?_
  decide +kernel

theorem step387074 : Forces 13 101 14 [1,4,0,13,6,0,11,8,0,3,7,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step387075 : Forces 13 101 14 [1,4,0,0,6,13,11,8,0,3,7,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step387076 : Forces 13 101 14 [1,4,0,0,6,0,11,8,13,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step318066 : Forces 13 101 13 [1,4,0,0,6,0,11,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step387072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387073⟩, step387074⟩, True.intro⟩, step387075⟩, True.intro⟩, True.intro⟩, step387076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224651 : Forces 13 101 12 [1,4,0,0,6,0,11,8,0,3,7,2] [] Required := by
  refine advance 9 12 ?_ step318066
  decide +kernel

theorem step224652 : Forces 13 101 12 [1,4,0,0,6,0,0,8,11,3,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step145858 : Forces 13 101 11 [1,4,0,0,6,0,0,8,0,3,7,2] [] Required := by
  refine splitGap ?_ step224647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224648⟩, step224649⟩, True.intro⟩, step224650⟩, step224651⟩, True.intro⟩, step224652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84724 : Forces 13 101 10 [1,4,0,0,6,0,0,8,0,3,7,2] [] Required := by
  refine advance 9 11 ?_ step145858
  decide +kernel

theorem step40787 : Forces 13 101 9 [1,4,0,0,6,0,0,8,0,3,7,2] [] Required := by
  refine advance 10 12 ?_ step84724
  decide +kernel

theorem step40788 : Forces 13 101 9 [1,4,0,0,6,0,0,0,8,3,7,2] [] Required := by
  refine priced 3 [(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step18385 : Forces 13 101 8 [1,4,0,0,6,0,0,0,0,3,7,2] [] Required := by
  refine splitGap ?_ step40782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40783⟩, step40784⟩, True.intro⟩, step40785⟩, step40786⟩, step40787⟩, step40788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18386 : Forces 13 101 8 [1,4,0,0,0,6,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step40789 : Forces 13 101 9 [1,4,7,0,0,6,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step40790 : Forces 13 101 9 [1,4,7,8,0,6,0,0,0,3,0,2] [] Required := by
  refine priced 9999 [(263,p 0x64c5a8caa990730f18a40c51852882942),(263,p 0x64c5a8caa890730f18a40c51852882942),(263,p 0xc98b51955120e61e3148),(790,p 0xc98b51555120e61a2948),(263,p 0xc98b5155511ce61a2948),(263,p 0xc98b5154d11ce61a2948)] ?_
  decide +kernel

theorem step84725 : Forces 13 101 10 [1,4,7,0,8,6,0,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839478a41852082902),(1,p 0x64c5a8ca6990730739468841842082102),(1,p 0x3262d44d34473982908)] ?_
  decide +kernel

theorem step84726 : Forces 13 101 10 [1,4,7,9,8,6,0,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c8),(1,p 0x3262d46534c839839ca),(1,p 0x19316a269a239cc)] ?_
  decide +kernel

theorem step145859 : Forces 13 101 11 [1,4,7,0,8,6,9,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step145860 : Forces 13 101 11 [1,4,7,10,8,6,9,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step387077 : Forces 13 101 14 [1,4,7,0,8,6,9,10,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387078 : Forces 13 101 14 [1,4,7,13,8,6,9,10,0,3,0,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step387079 : Forces 13 101 14 [1,4,7,0,8,6,9,10,13,3,0,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step387080 : Forces 13 101 14 [1,4,7,0,8,6,9,10,0,3,13,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step318067 : Forces 13 101 13 [1,4,7,0,8,6,9,10,0,3,0,2] [] Required := by
  refine splitGap ?_ step387077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387079⟩, True.intro⟩, step387080⟩, True.intro⟩
  decide +kernel

theorem step224653 : Forces 13 101 12 [1,4,7,0,8,6,9,10,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318067
  decide +kernel

theorem step145861 : Forces 13 101 11 [1,4,7,0,8,6,9,10,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224653
  decide +kernel

theorem step145862 : Forces 13 101 11 [1,4,7,0,8,6,9,0,10,3,0,2] [] Required := by
  refine priced 5001 [(341,p 0x19316a18b499290714830941478c41862083102),(568,p 0xc98b5084202108)] ?_
  decide +kernel

theorem step145863 : Forces 13 101 11 [1,4,7,0,8,6,9,0,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84727 : Forces 13 101 10 [1,4,7,0,8,6,9,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145861⟩, step145862⟩, True.intro⟩, step145863⟩, True.intro⟩
  decide +kernel

theorem step145864 : Forces 13 101 11 [1,4,7,0,8,6,0,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step145865 : Forces 13 101 11 [1,4,7,10,8,6,0,9,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step387081 : Forces 13 101 14 [1,4,7,0,8,6,10,9,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387082 : Forces 13 101 14 [1,4,7,13,8,6,10,9,0,3,0,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step387083 : Forces 13 101 14 [1,4,7,0,8,6,10,9,13,3,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step387084 : Forces 13 101 14 [1,4,7,0,8,6,10,9,0,3,13,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step318068 : Forces 13 101 13 [1,4,7,0,8,6,10,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step387081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387083⟩, True.intro⟩, step387084⟩, True.intro⟩
  decide +kernel

theorem step224654 : Forces 13 101 12 [1,4,7,0,8,6,10,9,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318068
  decide +kernel

theorem step145866 : Forces 13 101 11 [1,4,7,0,8,6,10,9,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224654
  decide +kernel

theorem step145867 : Forces 13 101 11 [1,4,7,0,8,6,0,9,10,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x19316a18b48c5a0a92730839468c41862083102),(4,p 0x3262d44473982108),(1,p 0x39ce)] ?_
  decide +kernel

theorem step145868 : Forces 13 101 11 [1,4,7,0,8,6,0,9,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84728 : Forces 13 101 10 [1,4,7,0,8,6,0,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step145864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145865⟩, True.intro⟩, True.intro⟩, step145866⟩, True.intro⟩, step145867⟩, True.intro⟩, step145868⟩, True.intro⟩
  decide +kernel

theorem step84729 : Forces 13 101 10 [1,4,7,0,8,6,0,0,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step84730 : Forces 13 101 10 [1,4,7,0,8,6,0,0,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40791 : Forces 13 101 9 [1,4,7,0,8,6,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84726⟩, True.intro⟩, True.intro⟩, step84727⟩, step84728⟩, step84729⟩, True.intro⟩, step84730⟩, True.intro⟩
  decide +kernel

theorem step84731 : Forces 13 101 10 [1,4,7,0,0,6,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step84732 : Forces 13 101 10 [1,4,7,9,0,6,8,0,0,3,0,2] [] Required := by
  refine priced 10007 [(313,p 0x3262d465929071483111ca40e51862883142),(833,p 0x64c5a8aaa420e21061a2948),(1042,p 0x3262d455121071a2948)] ?_
  decide +kernel

theorem step145869 : Forces 13 101 11 [1,4,7,0,9,6,8,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step145870 : Forces 13 101 11 [1,4,7,10,9,6,8,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a),(1,p 0xc98b5194c941c420c),(1,p 0x64c5a89a6420e)] ?_
  decide +kernel

theorem step145871 : Forces 13 101 11 [1,4,7,0,9,6,8,10,0,3,0,2] [] Required := by
  refine priced 9999 [(283,p 0x19316a326250312714930a49488e41872083902),(94,p 0xc98b5152928162106),(1604,p 0xc98b5152528162106),(94,p 0x3262d45494a02108)] ?_
  decide +kernel

theorem step145872 : Forces 13 101 11 [1,4,7,0,9,6,8,0,10,3,0,2] [] Required := by
  refine priced 5001 [(341,p 0x19316a18b499290714830941478c41862083102),(568,p 0xc98b5084202108)] ?_
  decide +kernel

theorem step145873 : Forces 13 101 11 [1,4,7,0,9,6,8,0,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84733 : Forces 13 101 10 [1,4,7,0,9,6,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step145869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step145871⟩, step145872⟩, True.intro⟩, step145873⟩, True.intro⟩
  decide +kernel

theorem step84734 : Forces 13 101 10 [1,4,7,0,0,6,8,9,0,3,0,2] [] Required := by
  refine priced 10002 [(385,p 0x19316a32525029272268a41842082102),(1153,p 0xc98b51529281e58841842082102),(770,p 0x3262d45494a07922106),(384,p 0x294a)] ?_
  decide +kernel

theorem step84735 : Forces 13 101 10 [1,4,7,0,0,6,8,0,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step84736 : Forces 13 101 10 [1,4,7,0,0,6,8,0,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40792 : Forces 13 101 9 [1,4,7,0,0,6,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84732⟩, step84733⟩, True.intro⟩, True.intro⟩, step84734⟩, step84735⟩, True.intro⟩, step84736⟩, True.intro⟩
  decide +kernel

theorem step84737 : Forces 13 101 10 [1,4,7,0,0,6,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step84738 : Forces 13 101 10 [1,4,7,9,0,6,0,8,0,3,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step145874 : Forces 13 101 11 [1,4,7,0,9,6,0,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step145875 : Forces 13 101 11 [1,4,7,10,9,6,0,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step387085 : Forces 13 101 14 [1,4,7,0,9,6,10,8,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387086 : Forces 13 101 14 [1,4,7,13,9,6,10,8,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step387087 : Forces 13 101 14 [1,4,7,0,9,6,10,8,13,3,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step387088 : Forces 13 101 14 [1,4,7,0,9,6,10,8,0,3,13,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step318069 : Forces 13 101 13 [1,4,7,0,9,6,10,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step387085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387087⟩, True.intro⟩, step387088⟩, True.intro⟩
  decide +kernel

theorem step224655 : Forces 13 101 12 [1,4,7,0,9,6,10,8,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318069
  decide +kernel

theorem step145876 : Forces 13 101 11 [1,4,7,0,9,6,10,8,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224655
  decide +kernel

theorem step145877 : Forces 13 101 11 [1,4,7,0,9,6,0,8,10,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x19316a18b48c5a0a92730839468c41862083102),(4,p 0x3262d44473982108),(1,p 0x39ce)] ?_
  decide +kernel

theorem step145878 : Forces 13 101 11 [1,4,7,0,9,6,0,8,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84739 : Forces 13 101 10 [1,4,7,0,9,6,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step145874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145875⟩, True.intro⟩, True.intro⟩, step145876⟩, True.intro⟩, step145877⟩, True.intro⟩, step145878⟩, True.intro⟩
  decide +kernel

theorem step84740 : Forces 13 101 10 [1,4,7,0,0,6,9,8,0,3,0,2] [] Required := by
  refine priced 10002 [(385,p 0x19316a32525029272268a41842082102),(1153,p 0xc98b51529281e58841842082102),(770,p 0x3262d45494a07922106),(384,p 0x294a)] ?_
  decide +kernel

theorem step84741 : Forces 13 101 10 [1,4,7,0,0,6,0,8,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step84742 : Forces 13 101 10 [1,4,7,0,0,6,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40793 : Forces 13 101 9 [1,4,7,0,0,6,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84738⟩, step84739⟩, True.intro⟩, step84740⟩, True.intro⟩, step84741⟩, True.intro⟩, step84742⟩, True.intro⟩
  decide +kernel

theorem step40794 : Forces 13 101 9 [1,4,7,0,0,6,0,0,8,3,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step40795 : Forces 13 101 9 [1,4,7,0,0,6,0,0,0,3,8,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step18387 : Forces 13 101 8 [1,4,7,0,0,6,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40790⟩, step40791⟩, True.intro⟩, step40792⟩, step40793⟩, step40794⟩, True.intro⟩, step40795⟩, True.intro⟩
  decide +kernel

end Pure13L101
