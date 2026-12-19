import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31946 : Forces 13 101 9 [1,3,0,0,5,6,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step31947 : Forces 13 101 9 [1,3,8,0,5,6,7,0,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step31948 : Forces 13 101 9 [1,3,0,8,5,6,7,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step31949 : Forces 13 101 9 [1,3,0,0,5,6,7,8,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step67861 : Forces 13 101 10 [1,3,0,0,5,6,7,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step67862 : Forces 13 101 10 [1,3,9,0,5,6,7,0,8,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step67863 : Forces 13 101 10 [1,3,0,9,5,6,7,0,8,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0x32c98a4992907128309414420834618830c2),(222,p 0xcb2629254941c420c2c518828c2),(1667,p 0x325294)] ?_
  decide +kernel

theorem step67864 : Forces 13 101 10 [1,3,0,0,5,6,7,9,8,0,0,2] [] Required := by
  refine priced 99 [(5,p 0x32c98a48c520628e314614a2933c718838c2),(1,p 0x659294914a40b1c318818c2),(7,p 0x32a94a4891c318818c2)] ?_
  decide +kernel

theorem step124104 : Forces 13 101 11 [1,3,0,0,5,6,7,0,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step124105 : Forces 13 101 11 [1,3,10,0,5,6,7,0,8,9,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step124106 : Forces 13 101 11 [1,3,0,10,5,6,7,0,8,9,0,2] [] Required := by
  refine priced 10006 [(167,p 0x19316a18b499310714830a4144a083c718838c2),(500,p 0x19316a18b499290714830941442083c718838c2),(2166,p 0x62d6)] ?_
  decide +kernel

theorem step124107 : Forces 13 101 11 [1,3,0,0,5,6,7,10,8,9,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step413506 : Forces 13 101 15 [1,3,0,0,5,6,7,0,8,9,10,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step413507 : Forces 13 101 15 [1,3,14,0,5,6,7,0,8,9,10,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step413508 : Forces 13 101 15 [1,3,0,14,5,6,7,0,8,9,10,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step413509 : Forces 13 101 15 [1,3,0,0,5,6,7,14,8,9,10,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step367719 : Forces 13 101 14 [1,3,0,0,5,6,7,0,8,9,10,2] [] Required := by
  refine splitGap ?_ step413506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413507⟩, step413508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287704 : Forces 13 101 13 [1,3,0,0,5,6,7,0,8,9,10,2] [] Required := by
  refine advance 5 7 ?_ step367719
  decide +kernel

theorem step198024 : Forces 13 101 12 [1,3,0,0,5,6,7,0,8,9,10,2] [] Required := by
  refine advance 10 12 ?_ step287704
  decide +kernel

theorem step124108 : Forces 13 101 11 [1,3,0,0,5,6,7,0,8,9,10,2] [] Required := by
  refine advance 4 6 ?_ step198024
  decide +kernel

theorem step67865 : Forces 13 101 10 [1,3,0,0,5,6,7,0,8,9,0,2] [] Required := by
  refine splitGap ?_ step124104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124105⟩, step124106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124107⟩, True.intro⟩, True.intro⟩, step124108⟩, True.intro⟩
  decide +kernel

theorem step67866 : Forces 13 101 10 [1,3,0,0,5,6,7,0,8,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step31950 : Forces 13 101 9 [1,3,0,0,5,6,7,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step67861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67862⟩, step67863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67864⟩, True.intro⟩, step67865⟩, step67866⟩, True.intro⟩
  decide +kernel

theorem step67867 : Forces 13 101 10 [1,3,0,0,5,6,7,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step67868 : Forces 13 101 10 [1,3,9,0,5,6,7,0,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step67869 : Forces 13 101 10 [1,3,0,9,5,6,7,0,0,8,0,2] [] Required := by
  refine priced 5001 [(52,p 0x3262d4659310714830a4144a083c718838c2),(469,p 0x19316a32a928388418420a2c518828c2),(781,p 0x316b264210),(52,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step67870 : Forces 13 101 10 [1,3,0,0,5,6,7,9,0,8,0,2] [] Required := by
  refine priced 10000 [(117,p 0x3262d464c4a0624e31261892953c718838c2),(263,p 0x3262d464c4a0624e29261492933c718838c2),(88,p 0x64c5a8a92940f1c318818c2),(1345,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step124109 : Forces 13 101 11 [1,3,0,0,5,6,7,0,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step124110 : Forces 13 101 11 [1,3,10,0,5,6,7,0,9,8,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step124111 : Forces 13 101 11 [1,3,0,10,5,6,7,0,9,8,0,2] [] Required := by
  refine priced 10006 [(167,p 0x19316a18b499310714830a4144a083c718838c2),(500,p 0x19316a18b499290714830941442083c718838c2),(2166,p 0x62d6)] ?_
  decide +kernel

theorem step124112 : Forces 13 101 11 [1,3,0,0,5,6,7,10,9,8,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step124113 : Forces 13 101 11 [1,3,0,0,5,6,7,0,9,8,10,2] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step67871 : Forces 13 101 10 [1,3,0,0,5,6,7,0,9,8,0,2] [] Required := by
  refine splitGap ?_ step124109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124110⟩, step124111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124112⟩, True.intro⟩, True.intro⟩, step124113⟩, True.intro⟩
  decide +kernel

theorem step67872 : Forces 13 101 10 [1,3,0,0,5,6,7,0,0,8,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step31951 : Forces 13 101 9 [1,3,0,0,5,6,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step67867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67868⟩, step67869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67870⟩, step67871⟩, True.intro⟩, step67872⟩, True.intro⟩
  decide +kernel

theorem step67873 : Forces 13 101 10 [1,3,0,0,5,6,7,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step67874 : Forces 13 101 10 [1,3,9,0,5,6,7,0,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step67875 : Forces 13 101 10 [1,3,0,9,5,6,7,0,0,0,8,2] [] Required := by
  refine priced 9997 [(392,p 0x196592907128309414420834618830c2),(588,p 0xcb2a928388418420a2c518828c2),(785,p 0xaa64210),(392,p 0x2a4a52),(784,p 0x5294)] ?_
  decide +kernel

theorem step67876 : Forces 13 101 10 [1,3,0,0,5,6,7,9,0,0,8,2] [] Required := by
  refine priced 4999 [(128,p 0x1964c4a0524e25261292933c718838c2),(641,p 0x655252812938d1c318818c2),(385,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step287705 : Forces 13 101 13 [1,3,0,0,5,6,7,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step287706 : Forces 13 101 13 [1,3,12,0,5,6,7,0,9,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step413510 : Forces 13 101 15 [1,3,0,12,5,6,7,0,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step413511 : Forces 13 101 15 [1,3,14,12,5,6,7,0,9,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step413512 : Forces 13 101 15 [1,3,0,12,5,6,7,14,9,0,8,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step413513 : Forces 13 101 15 [1,3,0,12,5,6,7,0,9,14,8,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step367720 : Forces 13 101 14 [1,3,0,12,5,6,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step413510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413512⟩, True.intro⟩, step413513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287707 : Forces 13 101 13 [1,3,0,12,5,6,7,0,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step367720
  decide +kernel

theorem step413514 : Forces 13 101 15 [1,3,0,0,5,6,7,12,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step413515 : Forces 13 101 15 [1,3,14,0,5,6,7,12,9,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step413516 : Forces 13 101 15 [1,3,0,14,5,6,7,12,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step436180 : Forces 13 101 16 [1,3,0,0,5,6,7,12,9,14,8,2] [15] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step436181 : Forces 13 101 16 [1,3,15,0,5,6,7,12,9,14,8,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step436182 : Forces 13 101 16 [1,3,0,15,5,6,7,12,9,14,8,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step413517 : Forces 13 101 15 [1,3,0,0,5,6,7,12,9,14,8,2] [] Required := by
  refine splitGap ?_ step436180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436181⟩, step436182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367721 : Forces 13 101 14 [1,3,0,0,5,6,7,12,9,0,8,2] [] Required := by
  refine splitGap ?_ step413514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413515⟩, step413516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287708 : Forces 13 101 13 [1,3,0,0,5,6,7,12,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step367721
  decide +kernel

theorem step413518 : Forces 13 101 15 [1,3,0,0,5,6,7,0,9,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step413519 : Forces 13 101 15 [1,3,14,0,5,6,7,0,9,12,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step436183 : Forces 13 101 16 [1,3,0,14,5,6,7,0,9,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step436184 : Forces 13 101 16 [1,3,15,14,5,6,7,0,9,12,8,2] [] Required := by
  refine collision 2 4 8 11 29 ?_
  decide +kernel

theorem step436185 : Forces 13 101 16 [1,3,0,14,5,6,7,15,9,12,8,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step413520 : Forces 13 101 15 [1,3,0,14,5,6,7,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step436183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436185⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413521 : Forces 13 101 15 [1,3,0,0,5,6,7,14,9,12,8,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step367722 : Forces 13 101 14 [1,3,0,0,5,6,7,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step413518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413519⟩, step413520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287709 : Forces 13 101 13 [1,3,0,0,5,6,7,0,9,12,8,2] [] Required := by
  refine advance 5 7 ?_ step367722
  decide +kernel

theorem step198025 : Forces 13 101 12 [1,3,0,0,5,6,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step287705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287706⟩, step287707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287708⟩, True.intro⟩, step287709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124114 : Forces 13 101 11 [1,3,0,0,5,6,7,0,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step198025
  decide +kernel

theorem step67877 : Forces 13 101 10 [1,3,0,0,5,6,7,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124114
  decide +kernel

theorem step67878 : Forces 13 101 10 [1,3,0,0,5,6,7,0,0,9,8,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step31952 : Forces 13 101 9 [1,3,0,0,5,6,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step67873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67874⟩, step67875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67876⟩, step67877⟩, step67878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14398 : Forces 13 101 8 [1,3,0,0,5,6,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step31946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31947⟩, step31948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31949⟩, step31950⟩, step31951⟩, step31952⟩, True.intro⟩
  decide +kernel

theorem step31953 : Forces 13 101 9 [1,3,0,0,5,6,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step31954 : Forces 13 101 9 [1,3,8,0,5,6,0,7,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step31955 : Forces 13 101 9 [1,3,0,8,5,6,0,7,0,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step31956 : Forces 13 101 9 [1,3,0,0,5,6,8,7,0,0,0,2] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step67879 : Forces 13 101 10 [1,3,0,0,5,6,0,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step67880 : Forces 13 101 10 [1,3,9,0,5,6,0,7,8,0,0,2] [] Required := by
  refine priced 9998 [(476,p 0x32c98a48c520a92730939488e41862083102),(238,p 0x32c98a48c520990730839468c41862083102),(2143,p 0x64a52839ce)] ?_
  decide +kernel

theorem step67881 : Forces 13 101 10 [1,3,0,9,5,6,0,7,8,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step67882 : Forces 13 101 10 [1,3,0,0,5,6,9,7,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step124115 : Forces 13 101 11 [1,3,0,0,5,6,0,7,8,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step124116 : Forces 13 101 11 [1,3,10,0,5,6,0,7,8,9,0,2] [] Required := by
  refine priced 50 [(2,p 0x19316a18b48c5a0b94730a39478c41862083102),(1,p 0x19316a18b48c5a0a92730939468c41862083102),(12,p 0x18b58739c2108)] ?_
  decide +kernel

theorem step124117 : Forces 13 101 11 [1,3,0,10,5,6,0,7,8,9,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step124118 : Forces 13 101 11 [1,3,0,0,5,6,10,7,8,9,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step367723 : Forces 13 101 14 [1,3,0,0,5,6,0,7,8,9,10,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step367724 : Forces 13 101 14 [1,3,13,0,5,6,0,7,8,9,10,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step367725 : Forces 13 101 14 [1,3,0,13,5,6,0,7,8,9,10,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step367726 : Forces 13 101 14 [1,3,0,0,5,6,13,7,8,9,10,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step287710 : Forces 13 101 13 [1,3,0,0,5,6,0,7,8,9,10,2] [] Required := by
  refine splitGap ?_ step367723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367724⟩, step367725⟩, True.intro⟩, True.intro⟩, step367726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198026 : Forces 13 101 12 [1,3,0,0,5,6,0,7,8,9,10,2] [] Required := by
  refine advance 10 12 ?_ step287710
  decide +kernel

theorem step124119 : Forces 13 101 11 [1,3,0,0,5,6,0,7,8,9,10,2] [] Required := by
  refine advance 4 6 ?_ step198026
  decide +kernel

theorem step67883 : Forces 13 101 10 [1,3,0,0,5,6,0,7,8,9,0,2] [] Required := by
  refine splitGap ?_ step124115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124116⟩, step124117⟩, True.intro⟩, True.intro⟩, step124118⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124119⟩, True.intro⟩
  decide +kernel

theorem step67884 : Forces 13 101 10 [1,3,0,0,5,6,0,7,8,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step31957 : Forces 13 101 9 [1,3,0,0,5,6,0,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step67879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67880⟩, step67881⟩, True.intro⟩, True.intro⟩, step67882⟩, True.intro⟩, True.intro⟩, step67883⟩, step67884⟩, True.intro⟩
  decide +kernel

theorem step67885 : Forces 13 101 10 [1,3,0,0,5,6,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step124120 : Forces 13 101 11 [1,3,9,0,5,6,0,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step124121 : Forces 13 101 11 [1,3,9,10,5,6,0,7,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step124122 : Forces 13 101 11 [1,3,9,0,5,6,10,7,0,8,0,2] [] Required := by
  refine priced 10006 [(455,p 0x19316a326250292714930949488e41862083102),(909,p 0x3262d45494a02908),(1363,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step124123 : Forces 13 101 11 [1,3,9,0,5,6,0,7,10,8,0,2] [] Required := by
  refine priced 9998 [(769,p 0x19316a18b48c5a0a94730a39478c41862083102),(1923,p 0x62d6)] ?_
  decide +kernel

theorem step124124 : Forces 13 101 11 [1,3,9,0,5,6,0,7,0,8,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step67886 : Forces 13 101 10 [1,3,9,0,5,6,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step124120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124121⟩, True.intro⟩, True.intro⟩, step124122⟩, True.intro⟩, step124123⟩, True.intro⟩, step124124⟩, True.intro⟩
  decide +kernel

theorem step67887 : Forces 13 101 10 [1,3,0,9,5,6,0,7,0,8,0,2] [] Required := by
  refine priced 33 [(2,p 0x3262d464c4a0a92730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step67888 : Forces 13 101 10 [1,3,0,0,5,6,9,7,0,8,0,2] [] Required := by
  refine priced 10005 [(298,p 0x3262d464c4a0524e29261292913c618830c2),(119,p 0x19316a325250252712930d1c318818c2),(1726,p 0x64c5a8a92940d1c318818c2)] ?_
  decide +kernel

theorem step124125 : Forces 13 101 11 [1,3,0,0,5,6,0,7,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step124126 : Forces 13 101 11 [1,3,10,0,5,6,0,7,9,8,0,2] [] Required := by
  refine priced 9998 [(323,p 0x19316a18b48c5a0a94730939478c41862083102),(483,p 0x19316a18b48c5a0a92730839468c41862083102),(1775,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step124127 : Forces 13 101 11 [1,3,0,10,5,6,0,7,9,8,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step124128 : Forces 13 101 11 [1,3,0,0,5,6,10,7,9,8,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step367727 : Forces 13 101 14 [1,3,0,0,5,6,0,7,9,8,10,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step367728 : Forces 13 101 14 [1,3,13,0,5,6,0,7,9,8,10,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step367729 : Forces 13 101 14 [1,3,0,13,5,6,0,7,9,8,10,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step367730 : Forces 13 101 14 [1,3,0,0,5,6,13,7,9,8,10,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step287711 : Forces 13 101 13 [1,3,0,0,5,6,0,7,9,8,10,2] [] Required := by
  refine splitGap ?_ step367727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367728⟩, step367729⟩, True.intro⟩, True.intro⟩, step367730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198027 : Forces 13 101 12 [1,3,0,0,5,6,0,7,9,8,10,2] [] Required := by
  refine advance 10 12 ?_ step287711
  decide +kernel

theorem step124129 : Forces 13 101 11 [1,3,0,0,5,6,0,7,9,8,10,2] [] Required := by
  refine advance 4 6 ?_ step198027
  decide +kernel

theorem step67889 : Forces 13 101 10 [1,3,0,0,5,6,0,7,9,8,0,2] [] Required := by
  refine splitGap ?_ step124125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124126⟩, step124127⟩, True.intro⟩, True.intro⟩, step124128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124129⟩, True.intro⟩
  decide +kernel

theorem step67890 : Forces 13 101 10 [1,3,0,0,5,6,0,7,0,8,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step31958 : Forces 13 101 9 [1,3,0,0,5,6,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step67885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67886⟩, step67887⟩, True.intro⟩, True.intro⟩, step67888⟩, True.intro⟩, step67889⟩, True.intro⟩, step67890⟩, True.intro⟩
  decide +kernel

theorem step67891 : Forces 13 101 10 [1,3,0,0,5,6,0,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step67892 : Forces 13 101 10 [1,3,9,0,5,6,0,7,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step67893 : Forces 13 101 10 [1,3,0,9,5,6,0,7,0,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step287712 : Forces 13 101 13 [1,3,0,0,5,6,9,7,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step287713 : Forces 13 101 13 [1,3,12,0,5,6,9,7,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step287714 : Forces 13 101 13 [1,3,0,12,5,6,9,7,0,0,8,2] [] Required := by
  refine priced 10005 [(556,p 0x659312814938a4984a4a34618830c2),(555,p 0xcaa4a501c318818c2),(556,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step287715 : Forces 13 101 13 [1,3,0,0,5,6,9,7,12,0,8,2] [] Required := by
  refine priced 5001 [(139,p 0x326292314814a39134618830c2),(833,p 0xc94a48d1c318818c2),(278,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step287716 : Forces 13 101 13 [1,3,0,0,5,6,9,7,0,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step198028 : Forces 13 101 12 [1,3,0,0,5,6,9,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step287712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287713⟩, step287714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step287715⟩, step287716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124130 : Forces 13 101 11 [1,3,0,0,5,6,9,7,0,0,8,2] [] Required := by
  refine advance 4 6 ?_ step198028
  decide +kernel

theorem step67894 : Forces 13 101 10 [1,3,0,0,5,6,9,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124130
  decide +kernel

theorem step287717 : Forces 13 101 13 [1,3,0,0,5,6,0,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step287718 : Forces 13 101 13 [1,3,12,0,5,6,0,7,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step287719 : Forces 13 101 13 [1,3,0,12,5,6,0,7,9,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step367731 : Forces 13 101 14 [1,3,0,0,5,6,12,7,9,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step367732 : Forces 13 101 14 [1,3,13,0,5,6,12,7,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step367733 : Forces 13 101 14 [1,3,0,13,5,6,12,7,9,0,8,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step367734 : Forces 13 101 14 [1,3,0,0,5,6,12,7,9,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step287720 : Forces 13 101 13 [1,3,0,0,5,6,12,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step367731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367732⟩, step367733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367735 : Forces 13 101 14 [1,3,0,0,5,6,0,7,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step367736 : Forces 13 101 14 [1,3,13,0,5,6,0,7,9,12,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step413522 : Forces 13 101 15 [1,3,0,13,5,6,0,7,9,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413523 : Forces 13 101 15 [1,3,14,13,5,6,0,7,9,12,8,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step413524 : Forces 13 101 15 [1,3,0,13,5,6,14,7,9,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step367737 : Forces 13 101 14 [1,3,0,13,5,6,0,7,9,12,8,2] [] Required := by
  refine splitGap ?_ step413522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367738 : Forces 13 101 14 [1,3,0,0,5,6,13,7,9,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step287721 : Forces 13 101 13 [1,3,0,0,5,6,0,7,9,12,8,2] [] Required := by
  refine splitGap ?_ step367735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367736⟩, step367737⟩, True.intro⟩, True.intro⟩, step367738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step198029 : Forces 13 101 12 [1,3,0,0,5,6,0,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step287717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287718⟩, step287719⟩, True.intro⟩, True.intro⟩, step287720⟩, True.intro⟩, True.intro⟩, step287721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124131 : Forces 13 101 11 [1,3,0,0,5,6,0,7,9,0,8,2] [] Required := by
  refine advance 4 6 ?_ step198029
  decide +kernel

theorem step67895 : Forces 13 101 10 [1,3,0,0,5,6,0,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step124131
  decide +kernel

theorem step287722 : Forces 13 101 13 [1,3,0,0,5,6,0,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step367739 : Forces 13 101 14 [1,3,12,0,5,6,0,7,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step367740 : Forces 13 101 14 [1,3,12,13,5,6,0,7,0,9,8,2] [] Required := by
  refine priced 17 [(1,p 0x64c4a0992730839439c8),(1,p 0x64a4a0990730839439c8)] ?_
  decide +kernel

theorem step367741 : Forces 13 101 14 [1,3,12,0,5,6,13,7,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step413525 : Forces 13 101 15 [1,3,12,0,5,6,0,7,13,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step413526 : Forces 13 101 15 [1,3,12,14,5,6,0,7,13,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step413527 : Forces 13 101 15 [1,3,12,0,5,6,14,7,13,9,8,2] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step367742 : Forces 13 101 14 [1,3,12,0,5,6,0,7,13,9,8,2] [] Required := by
  refine splitGap ?_ step413525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step413526⟩, True.intro⟩, True.intro⟩, step413527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287723 : Forces 13 101 13 [1,3,12,0,5,6,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step367739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step367740⟩, True.intro⟩, True.intro⟩, step367741⟩, True.intro⟩, step367742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step287724 : Forces 13 101 13 [1,3,0,12,5,6,0,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step287725 : Forces 13 101 13 [1,3,0,0,5,6,12,7,0,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step287726 : Forces 13 101 13 [1,3,0,0,5,6,0,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step198030 : Forces 13 101 12 [1,3,0,0,5,6,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step287722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step287723⟩, step287724⟩, True.intro⟩, True.intro⟩, step287725⟩, True.intro⟩, step287726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124132 : Forces 13 101 11 [1,3,0,0,5,6,0,7,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step198030
  decide +kernel

theorem step67896 : Forces 13 101 10 [1,3,0,0,5,6,0,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step124132
  decide +kernel

theorem step31959 : Forces 13 101 9 [1,3,0,0,5,6,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step67891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67892⟩, step67893⟩, True.intro⟩, True.intro⟩, step67894⟩, True.intro⟩, step67895⟩, step67896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14399 : Forces 13 101 8 [1,3,0,0,5,6,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step31953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31954⟩, step31955⟩, True.intro⟩, True.intro⟩, step31956⟩, True.intro⟩, step31957⟩, step31958⟩, step31959⟩, True.intro⟩
  decide +kernel

end Pure13L101
