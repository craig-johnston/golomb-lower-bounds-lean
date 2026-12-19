import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22893 : Forces 13 101 9 [1,2,0,0,7,0,6,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22894 : Forces 13 101 9 [1,2,8,0,7,0,6,0,0,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x32caa4a0e44831468a41852082902),(2,p 0x154c8420318c)] ?_
  decide +kernel

theorem step101852 : Forces 13 101 11 [1,2,0,8,7,0,6,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step101853 : Forces 13 101 11 [1,2,10,8,7,0,6,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step167517 : Forces 13 101 12 [1,2,0,8,7,10,6,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step167518 : Forces 13 101 12 [1,2,11,8,7,10,6,0,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step167519 : Forces 13 101 12 [1,2,0,8,7,10,6,11,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step254753 : Forces 13 101 13 [1,2,0,8,7,10,6,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254754 : Forces 13 101 13 [1,2,12,8,7,10,6,0,11,0,4,5] [] Required := by
  refine collision 0 4 4 7 23 ?_
  decide +kernel

theorem step254755 : Forces 13 101 13 [1,2,0,8,7,10,6,12,11,0,4,5] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step254756 : Forces 13 101 13 [1,2,0,8,7,10,6,0,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167520 : Forces 13 101 12 [1,2,0,8,7,10,6,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step254753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254755⟩, True.intro⟩, step254756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167521 : Forces 13 101 12 [1,2,0,8,7,10,6,0,0,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step101854 : Forces 13 101 11 [1,2,0,8,7,10,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step167517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167519⟩, step167520⟩, step167521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167522 : Forces 13 101 12 [1,2,0,8,7,0,6,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step167523 : Forces 13 101 12 [1,2,11,8,7,0,6,10,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step254757 : Forces 13 101 13 [1,2,0,8,7,11,6,10,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254758 : Forces 13 101 13 [1,2,12,8,7,11,6,10,0,0,4,5] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step349835 : Forces 13 101 14 [1,2,0,8,7,11,6,10,12,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349836 : Forces 13 101 14 [1,2,13,8,7,11,6,10,12,0,4,5] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step349837 : Forces 13 101 14 [1,2,0,8,7,11,6,10,12,13,4,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step254759 : Forces 13 101 13 [1,2,0,8,7,11,6,10,12,0,4,5] [] Required := by
  refine splitGap ?_ step349835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254760 : Forces 13 101 13 [1,2,0,8,7,11,6,10,0,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167524 : Forces 13 101 12 [1,2,0,8,7,11,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step254757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254759⟩, step254760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254761 : Forces 13 101 13 [1,2,0,8,7,0,6,10,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step254762 : Forces 13 101 13 [1,2,12,8,7,0,6,10,11,0,4,5] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step254763 : Forces 13 101 13 [1,2,0,8,7,12,6,10,11,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254764 : Forces 13 101 13 [1,2,0,8,7,0,6,10,11,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step167525 : Forces 13 101 12 [1,2,0,8,7,0,6,10,11,0,4,5] [] Required := by
  refine splitGap ?_ step254761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254762⟩, True.intro⟩, True.intro⟩, step254763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167526 : Forces 13 101 12 [1,2,0,8,7,0,6,10,0,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step101855 : Forces 13 101 11 [1,2,0,8,7,0,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step167522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167523⟩, True.intro⟩, True.intro⟩, step167524⟩, True.intro⟩, True.intro⟩, step167525⟩, step167526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167527 : Forces 13 101 12 [1,2,0,8,7,0,6,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step167528 : Forces 13 101 12 [1,2,11,8,7,0,6,0,10,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step254765 : Forces 13 101 13 [1,2,0,8,7,11,6,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254766 : Forces 13 101 13 [1,2,12,8,7,11,6,0,10,0,4,5] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step254767 : Forces 13 101 13 [1,2,0,8,7,11,6,12,10,0,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254768 : Forces 13 101 13 [1,2,0,8,7,11,6,0,10,12,4,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step167529 : Forces 13 101 12 [1,2,0,8,7,11,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step254765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254767⟩, True.intro⟩, step254768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254769 : Forces 13 101 13 [1,2,0,8,7,0,6,11,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step254770 : Forces 13 101 13 [1,2,12,8,7,0,6,11,10,0,4,5] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step254771 : Forces 13 101 13 [1,2,0,8,7,12,6,11,10,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254772 : Forces 13 101 13 [1,2,0,8,7,0,6,11,10,12,4,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step167530 : Forces 13 101 12 [1,2,0,8,7,0,6,11,10,0,4,5] [] Required := by
  refine splitGap ?_ step254769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254770⟩, True.intro⟩, True.intro⟩, step254771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167531 : Forces 13 101 12 [1,2,0,8,7,0,6,0,10,11,4,5] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step101856 : Forces 13 101 11 [1,2,0,8,7,0,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step167527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167528⟩, True.intro⟩, True.intro⟩, step167529⟩, True.intro⟩, step167530⟩, True.intro⟩, step167531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167532 : Forces 13 101 12 [1,2,0,8,7,0,6,0,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step167533 : Forces 13 101 12 [1,2,11,8,7,0,6,0,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step254773 : Forces 13 101 13 [1,2,0,8,7,11,6,0,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step254774 : Forces 13 101 13 [1,2,12,8,7,11,6,0,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step254775 : Forces 13 101 13 [1,2,0,8,7,11,6,12,0,10,4,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step254776 : Forces 13 101 13 [1,2,0,8,7,11,6,0,12,10,4,5] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step167534 : Forces 13 101 12 [1,2,0,8,7,11,6,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step254773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254775⟩, step254776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254777 : Forces 13 101 13 [1,2,0,8,7,0,6,11,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step254778 : Forces 13 101 13 [1,2,12,8,7,0,6,11,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step254779 : Forces 13 101 13 [1,2,0,8,7,12,6,11,0,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step349838 : Forces 13 101 14 [1,2,0,8,7,0,6,11,12,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step349839 : Forces 13 101 14 [1,2,13,8,7,0,6,11,12,10,4,5] [] Required := by
  refine collision 0 5 8 12 31 ?_
  decide +kernel

theorem step349840 : Forces 13 101 14 [1,2,0,8,7,13,6,11,12,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step254780 : Forces 13 101 13 [1,2,0,8,7,0,6,11,12,10,4,5] [] Required := by
  refine splitGap ?_ step349838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349839⟩, True.intro⟩, True.intro⟩, step349840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167535 : Forces 13 101 12 [1,2,0,8,7,0,6,11,0,10,4,5] [] Required := by
  refine splitGap ?_ step254777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254778⟩, True.intro⟩, True.intro⟩, step254779⟩, True.intro⟩, True.intro⟩, step254780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254781 : Forces 13 101 13 [1,2,0,8,7,0,6,0,11,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step254782 : Forces 13 101 13 [1,2,12,8,7,0,6,0,11,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step254783 : Forces 13 101 13 [1,2,0,8,7,12,6,0,11,10,4,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step349841 : Forces 13 101 14 [1,2,0,8,7,0,6,12,11,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step349842 : Forces 13 101 14 [1,2,13,8,7,0,6,12,11,10,4,5] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step349843 : Forces 13 101 14 [1,2,0,8,7,13,6,12,11,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step254784 : Forces 13 101 13 [1,2,0,8,7,0,6,12,11,10,4,5] [] Required := by
  refine splitGap ?_ step349841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349842⟩, True.intro⟩, True.intro⟩, step349843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167536 : Forces 13 101 12 [1,2,0,8,7,0,6,0,11,10,4,5] [] Required := by
  refine splitGap ?_ step254781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254782⟩, True.intro⟩, True.intro⟩, step254783⟩, True.intro⟩, step254784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101857 : Forces 13 101 11 [1,2,0,8,7,0,6,0,0,10,4,5] [] Required := by
  refine splitGap ?_ step167532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167533⟩, True.intro⟩, True.intro⟩, step167534⟩, True.intro⟩, step167535⟩, step167536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51307 : Forces 13 101 10 [1,2,0,8,7,0,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101853⟩, True.intro⟩, True.intro⟩, step101854⟩, True.intro⟩, step101855⟩, step101856⟩, step101857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22895 : Forces 13 101 9 [1,2,0,8,7,0,6,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51307
  decide +kernel

theorem step101858 : Forces 13 101 11 [1,2,0,0,7,8,6,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step101859 : Forces 13 101 11 [1,2,10,0,7,8,6,0,0,0,4,5] [] Required := by
  refine priced 2 [(1,p 0x174c84202108),(1,p 0x4c84202108)] ?_
  decide +kernel

theorem step167537 : Forces 13 101 12 [1,2,0,10,7,8,6,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step167538 : Forces 13 101 12 [1,2,11,10,7,8,6,0,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step167539 : Forces 13 101 12 [1,2,0,10,7,8,6,11,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step254785 : Forces 13 101 13 [1,2,0,10,7,8,6,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254786 : Forces 13 101 13 [1,2,12,10,7,8,6,0,11,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step349844 : Forces 13 101 14 [1,2,0,10,7,8,6,12,11,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349845 : Forces 13 101 14 [1,2,13,10,7,8,6,12,11,0,4,5] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step349846 : Forces 13 101 14 [1,2,0,10,7,8,6,12,11,13,4,5] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step254787 : Forces 13 101 13 [1,2,0,10,7,8,6,12,11,0,4,5] [] Required := by
  refine splitGap ?_ step349844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254788 : Forces 13 101 13 [1,2,0,10,7,8,6,0,11,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step167540 : Forces 13 101 12 [1,2,0,10,7,8,6,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step254785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254787⟩, True.intro⟩, step254788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167541 : Forces 13 101 12 [1,2,0,10,7,8,6,0,0,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step101860 : Forces 13 101 11 [1,2,0,10,7,8,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step167537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167539⟩, step167540⟩, step167541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167542 : Forces 13 101 12 [1,2,0,0,7,8,6,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step167543 : Forces 13 101 12 [1,2,11,0,7,8,6,10,0,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step254789 : Forces 13 101 13 [1,2,0,11,7,8,6,10,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254790 : Forces 13 101 13 [1,2,12,11,7,8,6,10,0,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step349847 : Forces 13 101 14 [1,2,0,11,7,8,6,10,12,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step349848 : Forces 13 101 14 [1,2,13,11,7,8,6,10,12,0,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step349849 : Forces 13 101 14 [1,2,0,11,7,8,6,10,12,13,4,5] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step254791 : Forces 13 101 13 [1,2,0,11,7,8,6,10,12,0,4,5] [] Required := by
  refine splitGap ?_ step349847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254792 : Forces 13 101 13 [1,2,0,11,7,8,6,10,0,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step167544 : Forces 13 101 12 [1,2,0,11,7,8,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step254789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254791⟩, step254792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167545 : Forces 13 101 12 [1,2,0,0,7,8,6,10,11,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step167546 : Forces 13 101 12 [1,2,0,0,7,8,6,10,0,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step101861 : Forces 13 101 11 [1,2,0,0,7,8,6,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step167542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167543⟩, step167544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167545⟩, step167546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167547 : Forces 13 101 12 [1,2,0,0,7,8,6,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step167548 : Forces 13 101 12 [1,2,11,0,7,8,6,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step254793 : Forces 13 101 13 [1,2,0,11,7,8,6,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254794 : Forces 13 101 13 [1,2,12,11,7,8,6,0,10,0,4,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step254795 : Forces 13 101 13 [1,2,0,11,7,8,6,12,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254796 : Forces 13 101 13 [1,2,0,11,7,8,6,0,10,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step167549 : Forces 13 101 12 [1,2,0,11,7,8,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step254793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254795⟩, True.intro⟩, step254796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167550 : Forces 13 101 12 [1,2,0,0,7,8,6,11,10,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step167551 : Forces 13 101 12 [1,2,0,0,7,8,6,0,10,11,4,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step101862 : Forces 13 101 11 [1,2,0,0,7,8,6,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step167547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167548⟩, step167549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167550⟩, True.intro⟩, step167551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101863 : Forces 13 101 11 [1,2,0,0,7,8,6,0,0,10,4,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step51308 : Forces 13 101 10 [1,2,0,0,7,8,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step101858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101859⟩, step101860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101861⟩, step101862⟩, step101863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22896 : Forces 13 101 9 [1,2,0,0,7,8,6,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51308
  decide +kernel

theorem step101864 : Forces 13 101 11 [1,2,0,0,7,0,6,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step101865 : Forces 13 101 11 [1,2,10,0,7,0,6,8,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step167552 : Forces 13 101 12 [1,2,0,10,7,0,6,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step167553 : Forces 13 101 12 [1,2,11,10,7,0,6,8,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step167554 : Forces 13 101 12 [1,2,0,10,7,11,6,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step254797 : Forces 13 101 13 [1,2,0,10,7,0,6,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step254798 : Forces 13 101 13 [1,2,12,10,7,0,6,8,11,0,4,5] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step254799 : Forces 13 101 13 [1,2,0,10,7,12,6,8,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step254800 : Forces 13 101 13 [1,2,0,10,7,0,6,8,11,12,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step167555 : Forces 13 101 12 [1,2,0,10,7,0,6,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step254797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254798⟩, True.intro⟩, True.intro⟩, step254799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254801 : Forces 13 101 13 [1,2,0,10,7,0,6,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step254802 : Forces 13 101 13 [1,2,12,10,7,0,6,8,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step349850 : Forces 13 101 14 [1,2,0,10,7,12,6,8,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349851 : Forces 13 101 14 [1,2,13,10,7,12,6,8,0,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349852 : Forces 13 101 14 [1,2,0,10,7,12,6,8,13,11,4,5] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step254803 : Forces 13 101 13 [1,2,0,10,7,12,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step349850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254804 : Forces 13 101 13 [1,2,0,10,7,0,6,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step167556 : Forces 13 101 12 [1,2,0,10,7,0,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step254801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254802⟩, True.intro⟩, True.intro⟩, step254803⟩, True.intro⟩, True.intro⟩, step254804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101866 : Forces 13 101 11 [1,2,0,10,7,0,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step167552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167553⟩, True.intro⟩, True.intro⟩, step167554⟩, True.intro⟩, True.intro⟩, step167555⟩, step167556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167557 : Forces 13 101 12 [1,2,0,0,7,10,6,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step167558 : Forces 13 101 12 [1,2,11,0,7,10,6,8,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step254805 : Forces 13 101 13 [1,2,0,11,7,10,6,8,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254806 : Forces 13 101 13 [1,2,12,11,7,10,6,8,0,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step254807 : Forces 13 101 13 [1,2,0,11,7,10,6,8,12,0,4,5] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step254808 : Forces 13 101 13 [1,2,0,11,7,10,6,8,0,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167559 : Forces 13 101 12 [1,2,0,11,7,10,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step254805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254807⟩, step254808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254809 : Forces 13 101 13 [1,2,0,0,7,10,6,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254810 : Forces 13 101 13 [1,2,12,0,7,10,6,8,11,0,4,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step254811 : Forces 13 101 13 [1,2,0,12,7,10,6,8,11,0,4,5] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step254812 : Forces 13 101 13 [1,2,0,0,7,10,6,8,11,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167560 : Forces 13 101 12 [1,2,0,0,7,10,6,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step254809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254810⟩, step254811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254813 : Forces 13 101 13 [1,2,0,0,7,10,6,8,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step254814 : Forces 13 101 13 [1,2,12,0,7,10,6,8,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step349853 : Forces 13 101 14 [1,2,0,12,7,10,6,8,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349854 : Forces 13 101 14 [1,2,13,12,7,10,6,8,0,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349855 : Forces 13 101 14 [1,2,0,12,7,10,6,8,13,11,4,5] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step254815 : Forces 13 101 13 [1,2,0,12,7,10,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step349853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254816 : Forces 13 101 13 [1,2,0,0,7,10,6,8,12,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step167561 : Forces 13 101 12 [1,2,0,0,7,10,6,8,0,11,4,5] [] Required := by
  refine splitGap ?_ step254813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254814⟩, step254815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101867 : Forces 13 101 11 [1,2,0,0,7,10,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step167557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167558⟩, step167559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167560⟩, step167561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167562 : Forces 13 101 12 [1,2,0,0,7,0,6,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step167563 : Forces 13 101 12 [1,2,11,0,7,0,6,8,10,0,4,5] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step167564 : Forces 13 101 12 [1,2,0,11,7,0,6,8,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step167565 : Forces 13 101 12 [1,2,0,0,7,11,6,8,10,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step167566 : Forces 13 101 12 [1,2,0,0,7,0,6,8,10,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step101868 : Forces 13 101 11 [1,2,0,0,7,0,6,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step167562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167563⟩, step167564⟩, True.intro⟩, step167565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101869 : Forces 13 101 11 [1,2,0,0,7,0,6,8,0,10,4,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step51309 : Forces 13 101 10 [1,2,0,0,7,0,6,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step101864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101865⟩, step101866⟩, True.intro⟩, step101867⟩, True.intro⟩, True.intro⟩, step101868⟩, step101869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22897 : Forces 13 101 9 [1,2,0,0,7,0,6,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51309
  decide +kernel

theorem step101870 : Forces 13 101 11 [1,2,0,0,7,0,6,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step167567 : Forces 13 101 12 [1,2,10,0,7,0,6,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step167568 : Forces 13 101 12 [1,2,10,11,7,0,6,0,8,0,4,5] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step404289 : Forces 13 101 15 [1,2,10,0,7,11,6,0,8,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404290 : Forces 13 101 15 [1,2,10,14,7,11,6,0,8,0,4,5] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step432333 : Forces 13 101 16 [1,2,10,0,7,11,6,14,8,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432334 : Forces 13 101 16 [1,2,10,15,7,11,6,14,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step432335 : Forces 13 101 16 [1,2,10,0,7,11,6,14,8,15,4,5] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step404291 : Forces 13 101 15 [1,2,10,0,7,11,6,14,8,0,4,5] [] Required := by
  refine splitGap ?_ step432333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404292 : Forces 13 101 15 [1,2,10,0,7,11,6,0,8,14,4,5] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step349856 : Forces 13 101 14 [1,2,10,0,7,11,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step404289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404291⟩, True.intro⟩, step404292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254817 : Forces 13 101 13 [1,2,10,0,7,11,6,0,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step349856
  decide +kernel

theorem step167569 : Forces 13 101 12 [1,2,10,0,7,11,6,0,8,0,4,5] [] Required := by
  refine advance 1 3 ?_ step254817
  decide +kernel

theorem step404293 : Forces 13 101 15 [1,2,10,0,7,0,6,11,8,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step432336 : Forces 13 101 16 [1,2,10,14,7,0,6,11,8,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step432337 : Forces 13 101 16 [1,2,10,14,7,15,6,11,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step432338 : Forces 13 101 16 [1,2,10,14,7,0,6,11,8,15,4,5] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step404294 : Forces 13 101 15 [1,2,10,14,7,0,6,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step432336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432339 : Forces 13 101 16 [1,2,10,0,7,14,6,11,8,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432340 : Forces 13 101 16 [1,2,10,15,7,14,6,11,8,0,4,5] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step432341 : Forces 13 101 16 [1,2,10,0,7,14,6,11,8,15,4,5] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step404295 : Forces 13 101 15 [1,2,10,0,7,14,6,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step432339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432342 : Forces 13 101 16 [1,2,10,0,7,0,6,11,8,14,4,5] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step432343 : Forces 13 101 16 [1,2,10,15,7,0,6,11,8,14,4,5] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step432344 : Forces 13 101 16 [1,2,10,0,7,15,6,11,8,14,4,5] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step404296 : Forces 13 101 15 [1,2,10,0,7,0,6,11,8,14,4,5] [] Required := by
  refine splitGap ?_ step432342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432343⟩, True.intro⟩, step432344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349857 : Forces 13 101 14 [1,2,10,0,7,0,6,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step404293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404294⟩, True.intro⟩, step404295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254818 : Forces 13 101 13 [1,2,10,0,7,0,6,11,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step349857
  decide +kernel

theorem step167570 : Forces 13 101 12 [1,2,10,0,7,0,6,11,8,0,4,5] [] Required := by
  refine advance 1 3 ?_ step254818
  decide +kernel

theorem step167571 : Forces 13 101 12 [1,2,10,0,7,0,6,0,8,11,4,5] [] Required := by
  refine priced 10001 [(435,p 0x2a4a0e3c731458a41852082902),(435,p 0x26420e3c731458841842082102),(2173,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step101871 : Forces 13 101 11 [1,2,10,0,7,0,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step167567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167568⟩, True.intro⟩, step167569⟩, True.intro⟩, step167570⟩, True.intro⟩, step167571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167572 : Forces 13 101 12 [1,2,0,10,7,0,6,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step167573 : Forces 13 101 12 [1,2,11,10,7,0,6,0,8,0,4,5] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step167574 : Forces 13 101 12 [1,2,0,10,7,11,6,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step167575 : Forces 13 101 12 [1,2,0,10,7,0,6,11,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step254819 : Forces 13 101 13 [1,2,0,10,7,0,6,0,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step254820 : Forces 13 101 13 [1,2,12,10,7,0,6,0,8,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254821 : Forces 13 101 13 [1,2,0,10,7,12,6,0,8,11,4,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step254822 : Forces 13 101 13 [1,2,0,10,7,0,6,12,8,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step167576 : Forces 13 101 12 [1,2,0,10,7,0,6,0,8,11,4,5] [] Required := by
  refine splitGap ?_ step254819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254820⟩, True.intro⟩, True.intro⟩, step254821⟩, True.intro⟩, step254822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101872 : Forces 13 101 11 [1,2,0,10,7,0,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step167572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167573⟩, True.intro⟩, True.intro⟩, step167574⟩, True.intro⟩, step167575⟩, True.intro⟩, step167576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167577 : Forces 13 101 12 [1,2,0,0,7,10,6,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step254823 : Forces 13 101 13 [1,2,11,0,7,10,6,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step254824 : Forces 13 101 13 [1,2,11,12,7,10,6,0,8,0,4,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step432345 : Forces 13 101 16 [1,2,11,0,7,10,6,12,8,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432346 : Forces 13 101 16 [1,2,11,15,7,10,6,12,8,0,4,5] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step432347 : Forces 13 101 16 [1,2,11,0,7,10,6,12,8,15,4,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step404297 : Forces 13 101 15 [1,2,11,0,7,10,6,12,8,0,4,5] [] Required := by
  refine splitGap ?_ step432345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349858 : Forces 13 101 14 [1,2,11,0,7,10,6,12,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step404297
  decide +kernel

theorem step254825 : Forces 13 101 13 [1,2,11,0,7,10,6,12,8,0,4,5] [] Required := by
  refine advance 1 3 ?_ step349858
  decide +kernel

theorem step254826 : Forces 13 101 13 [1,2,11,0,7,10,6,0,8,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167578 : Forces 13 101 12 [1,2,11,0,7,10,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step254823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step254824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254825⟩, True.intro⟩, step254826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254827 : Forces 13 101 13 [1,2,0,11,7,10,6,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step254828 : Forces 13 101 13 [1,2,12,11,7,10,6,0,8,0,4,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step254829 : Forces 13 101 13 [1,2,0,11,7,10,6,12,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254830 : Forces 13 101 13 [1,2,0,11,7,10,6,0,8,12,4,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step167579 : Forces 13 101 12 [1,2,0,11,7,10,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step254827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254829⟩, True.intro⟩, step254830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167580 : Forces 13 101 12 [1,2,0,0,7,10,6,11,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step167581 : Forces 13 101 12 [1,2,0,0,7,10,6,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step101873 : Forces 13 101 11 [1,2,0,0,7,10,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step167577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167578⟩, step167579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167580⟩, True.intro⟩, step167581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167582 : Forces 13 101 12 [1,2,0,0,7,0,6,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step254831 : Forces 13 101 13 [1,2,11,0,7,0,6,10,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step432348 : Forces 13 101 16 [1,2,11,12,7,0,6,10,8,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449278 : Forces 13 101 18 [1,2,11,12,7,15,6,10,8,0,4,5] [17] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step449279 : Forces 13 101 18 [1,2,11,12,7,15,6,10,8,17,4,5] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step444562 : Forces 13 101 17 [1,2,11,12,7,15,6,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step449278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432349 : Forces 13 101 16 [1,2,11,12,7,15,6,10,8,0,4,5] [] Required := by
  refine advance 6 8 ?_ step444562
  decide +kernel

theorem step432350 : Forces 13 101 16 [1,2,11,12,7,0,6,10,8,15,4,5] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step404298 : Forces 13 101 15 [1,2,11,12,7,0,6,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step432348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349859 : Forces 13 101 14 [1,2,11,12,7,0,6,10,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step404298
  decide +kernel

theorem step254832 : Forces 13 101 13 [1,2,11,12,7,0,6,10,8,0,4,5] [] Required := by
  refine advance 1 3 ?_ step349859
  decide +kernel

theorem step254833 : Forces 13 101 13 [1,2,11,0,7,12,6,10,8,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step254834 : Forces 13 101 13 [1,2,11,0,7,0,6,10,8,12,4,5] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step167583 : Forces 13 101 12 [1,2,11,0,7,0,6,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step254831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step254832⟩, True.intro⟩, step254833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167584 : Forces 13 101 12 [1,2,0,11,7,0,6,10,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step167585 : Forces 13 101 12 [1,2,0,0,7,11,6,10,8,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step167586 : Forces 13 101 12 [1,2,0,0,7,0,6,10,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step101874 : Forces 13 101 11 [1,2,0,0,7,0,6,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step167582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167583⟩, step167584⟩, True.intro⟩, step167585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167587 : Forces 13 101 12 [1,2,0,0,7,0,6,0,8,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step167588 : Forces 13 101 12 [1,2,11,0,7,0,6,0,8,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step167589 : Forces 13 101 12 [1,2,0,11,7,0,6,0,8,10,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step167590 : Forces 13 101 12 [1,2,0,0,7,11,6,0,8,10,4,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step167591 : Forces 13 101 12 [1,2,0,0,7,0,6,11,8,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101875 : Forces 13 101 11 [1,2,0,0,7,0,6,0,8,10,4,5] [] Required := by
  refine splitGap ?_ step167587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167588⟩, step167589⟩, True.intro⟩, step167590⟩, True.intro⟩, step167591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51310 : Forces 13 101 10 [1,2,0,0,7,0,6,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step101870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101871⟩, step101872⟩, True.intro⟩, step101873⟩, True.intro⟩, step101874⟩, True.intro⟩, step101875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22898 : Forces 13 101 9 [1,2,0,0,7,0,6,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51310
  decide +kernel

theorem step101876 : Forces 13 101 11 [1,2,0,0,7,0,6,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step101877 : Forces 13 101 11 [1,2,10,0,7,0,6,0,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step101878 : Forces 13 101 11 [1,2,0,10,7,0,6,0,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step101879 : Forces 13 101 11 [1,2,0,0,7,10,6,0,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step167592 : Forces 13 101 12 [1,2,0,0,7,0,6,10,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step167593 : Forces 13 101 12 [1,2,11,0,7,0,6,10,0,8,4,5] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831468a41852082902),(715,p 0x1294863182108),(2857,p 0x63182108),(714,p 0x318c)] ?_
  decide +kernel

theorem step349860 : Forces 13 101 14 [1,2,0,11,7,0,6,10,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349861 : Forces 13 101 14 [1,2,13,11,7,0,6,10,0,8,4,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step404299 : Forces 13 101 15 [1,2,0,11,7,13,6,10,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404300 : Forces 13 101 15 [1,2,14,11,7,13,6,10,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404301 : Forces 13 101 15 [1,2,0,11,7,13,6,10,14,8,4,5] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step349862 : Forces 13 101 14 [1,2,0,11,7,13,6,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step404299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349863 : Forces 13 101 14 [1,2,0,11,7,0,6,10,13,8,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step254835 : Forces 13 101 13 [1,2,0,11,7,0,6,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step349860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349861⟩, True.intro⟩, True.intro⟩, step349862⟩, True.intro⟩, True.intro⟩, step349863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167594 : Forces 13 101 12 [1,2,0,11,7,0,6,10,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step254835
  decide +kernel

theorem step167595 : Forces 13 101 12 [1,2,0,0,7,11,6,10,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step167596 : Forces 13 101 12 [1,2,0,0,7,0,6,10,11,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step101880 : Forces 13 101 11 [1,2,0,0,7,0,6,10,0,8,4,5] [] Required := by
  refine splitGap ?_ step167592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167593⟩, step167594⟩, True.intro⟩, step167595⟩, True.intro⟩, True.intro⟩, step167596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167597 : Forces 13 101 12 [1,2,0,0,7,0,6,0,10,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step167598 : Forces 13 101 12 [1,2,11,0,7,0,6,0,10,8,4,5] [] Required := by
  refine priced 10001 [(435,p 0x2a4a0e3c731458a41852082902),(435,p 0x26420e3c731458841842082102),(2173,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step167599 : Forces 13 101 12 [1,2,0,11,7,0,6,0,10,8,4,5] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step167600 : Forces 13 101 12 [1,2,0,0,7,11,6,0,10,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step167601 : Forces 13 101 12 [1,2,0,0,7,0,6,11,10,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step101881 : Forces 13 101 11 [1,2,0,0,7,0,6,0,10,8,4,5] [] Required := by
  refine splitGap ?_ step167597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167598⟩, step167599⟩, True.intro⟩, step167600⟩, True.intro⟩, step167601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51311 : Forces 13 101 10 [1,2,0,0,7,0,6,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step101876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101877⟩, step101878⟩, True.intro⟩, step101879⟩, True.intro⟩, step101880⟩, step101881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22899 : Forces 13 101 9 [1,2,0,0,7,0,6,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51311
  decide +kernel

theorem step10648 : Forces 13 101 8 [1,2,0,0,7,0,6,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step22893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22894⟩, step22895⟩, True.intro⟩, step22896⟩, True.intro⟩, step22897⟩, step22898⟩, step22899⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
