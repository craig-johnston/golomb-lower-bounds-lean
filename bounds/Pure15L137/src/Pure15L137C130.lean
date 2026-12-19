import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11877 : Forces 15 137 12 [1,3,0,0,0,6,0,0,10,9,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a4baa49cc44f34518828c2),(2,p 0xe96b50b5a4aa641cc3cd24418820c2),(2,p 0xb5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step11878 : Forces 15 137 12 [1,3,11,0,0,6,0,0,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step21983 : Forces 15 137 13 [1,3,0,11,0,6,0,0,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step21984 : Forces 15 137 13 [1,3,12,11,0,6,0,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step21985 : Forces 15 137 13 [1,3,0,11,12,6,0,0,10,9,0,8,5,2] [] Required := by
  refine priced 9997 [(625,p 0x3a72d439692ea94730939441c834618830c2),(156,p 0x3a72d435692aa92730839439c834618830c2),(156,p 0xb5ac89e39cc24318818c2)] ?_
  decide +kernel

theorem step36512 : Forces 15 137 15 [1,3,0,11,0,6,12,0,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36513 : Forces 15 137 15 [1,3,14,11,0,6,12,0,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step36514 : Forces 15 137 15 [1,3,0,11,14,6,12,0,10,9,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(370,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step40976 : Forces 15 137 17 [1,3,0,11,0,6,12,14,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40977 : Forces 15 137 17 [1,3,16,11,0,6,12,14,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step40978 : Forces 15 137 17 [1,3,0,11,16,6,12,14,10,9,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step40979 : Forces 15 137 17 [1,3,0,11,0,6,12,14,10,9,16,8,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step39172 : Forces 15 137 16 [1,3,0,11,0,6,12,14,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step40976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40977⟩, True.intro⟩, step40978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36515 : Forces 15 137 15 [1,3,0,11,0,6,12,14,10,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39172
  decide +kernel

theorem step36516 : Forces 15 137 15 [1,3,0,11,0,6,12,0,10,9,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31093 : Forces 15 137 14 [1,3,0,11,0,6,12,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36513⟩, True.intro⟩, step36514⟩, True.intro⟩, True.intro⟩, step36515⟩, True.intro⟩, True.intro⟩, step36516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21986 : Forces 15 137 13 [1,3,0,11,0,6,12,0,10,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31093
  decide +kernel

theorem step36517 : Forces 15 137 15 [1,3,0,11,0,6,0,12,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36518 : Forces 15 137 15 [1,3,14,11,0,6,0,12,10,9,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0xe98b51120e61a3148),(2,p 0x5ad63c7398314a)] ?_
  decide +kernel

theorem step36519 : Forces 15 137 15 [1,3,0,11,14,6,0,12,10,9,0,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step40980 : Forces 15 137 17 [1,3,0,11,0,6,14,12,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40981 : Forces 15 137 17 [1,3,16,11,0,6,14,12,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step40982 : Forces 15 137 17 [1,3,0,11,16,6,14,12,10,9,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step40983 : Forces 15 137 17 [1,3,0,11,0,6,14,12,10,9,16,8,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step39173 : Forces 15 137 16 [1,3,0,11,0,6,14,12,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step40980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40981⟩, True.intro⟩, step40982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36520 : Forces 15 137 15 [1,3,0,11,0,6,14,12,10,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39173
  decide +kernel

theorem step36521 : Forces 15 137 15 [1,3,0,11,0,6,0,12,10,9,14,8,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step31094 : Forces 15 137 14 [1,3,0,11,0,6,0,12,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36518⟩, True.intro⟩, step36519⟩, True.intro⟩, step36520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21987 : Forces 15 137 13 [1,3,0,11,0,6,0,12,10,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31094
  decide +kernel

theorem step21988 : Forces 15 137 13 [1,3,0,11,0,6,0,0,10,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step11879 : Forces 15 137 12 [1,3,0,11,0,6,0,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step21983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21984⟩, True.intro⟩, step21985⟩, True.intro⟩, step21986⟩, step21987⟩, True.intro⟩, True.intro⟩, step21988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11880 : Forces 15 137 12 [1,3,0,0,11,6,0,0,10,9,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e5a872d25d528e612728f34618830c2),(370,p 0x2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step21989 : Forces 15 137 13 [1,3,0,0,0,6,11,0,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c4a0c44f34518828c2),(2,p 0x74b5a85ad254941c420c3cd24418820c2),(2,p 0x2d6b26420e3491c318818c2)] ?_
  decide +kernel

theorem step21990 : Forces 15 137 13 [1,3,12,0,0,6,11,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36522 : Forces 15 137 15 [1,3,0,12,0,6,11,0,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step36523 : Forces 15 137 15 [1,3,14,12,0,6,11,0,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step36524 : Forces 15 137 15 [1,3,0,12,14,6,11,0,10,9,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(370,p 0x2d6b26420e1c318818c2)] ?_
  decide +kernel

theorem step40984 : Forces 15 137 17 [1,3,0,12,0,6,11,14,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40985 : Forces 15 137 17 [1,3,16,12,0,6,11,14,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step40986 : Forces 15 137 17 [1,3,0,12,16,6,11,14,10,9,0,8,5,2] [] Required := by
  refine collision 4 7 7 10 33 ?_
  decide +kernel

theorem step40987 : Forces 15 137 17 [1,3,0,12,0,6,11,14,10,9,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step39174 : Forces 15 137 16 [1,3,0,12,0,6,11,14,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step40984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40985⟩, True.intro⟩, step40986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36525 : Forces 15 137 15 [1,3,0,12,0,6,11,14,10,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39174
  decide +kernel

theorem step36526 : Forces 15 137 15 [1,3,0,12,0,6,11,0,10,9,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31095 : Forces 15 137 14 [1,3,0,12,0,6,11,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36523⟩, True.intro⟩, step36524⟩, True.intro⟩, True.intro⟩, step36525⟩, True.intro⟩, True.intro⟩, step36526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21991 : Forces 15 137 13 [1,3,0,12,0,6,11,0,10,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31095
  decide +kernel

theorem step21992 : Forces 15 137 13 [1,3,0,0,12,6,11,0,10,9,0,8,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step21993 : Forces 15 137 13 [1,3,0,0,0,6,11,12,10,9,0,8,5,2] [] Required := by
  refine priced 10004 [(345,p 0xe9cb50e5a462d04d134618830c2),(460,p 0x74e5a85ad244d24418820c2),(1034,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step21994 : Forces 15 137 13 [1,3,0,0,0,6,11,0,10,9,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step11881 : Forces 15 137 12 [1,3,0,0,0,6,11,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step21989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21990⟩, step21991⟩, step21992⟩, True.intro⟩, True.intro⟩, step21993⟩, True.intro⟩, True.intro⟩, step21994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21995 : Forces 15 137 13 [1,3,0,0,0,6,0,11,10,9,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step21996 : Forces 15 137 13 [1,3,12,0,0,6,0,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step36527 : Forces 15 137 15 [1,3,0,12,0,6,0,11,10,9,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step36528 : Forces 15 137 15 [1,3,14,12,0,6,0,11,10,9,0,8,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step36529 : Forces 15 137 15 [1,3,0,12,14,6,0,11,10,9,0,8,5,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0x2d6b1e39cc1c318818c2)] ?_
  decide +kernel

theorem step40988 : Forces 15 137 17 [1,3,0,12,0,6,14,11,10,9,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step40989 : Forces 15 137 17 [1,3,16,12,0,6,14,11,10,9,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step42202 : Forces 15 137 18 [1,3,0,12,16,6,14,11,10,9,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42203 : Forces 15 137 18 [1,3,17,12,16,6,14,11,10,9,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step42204 : Forces 15 137 18 [1,3,0,12,16,6,14,11,10,9,17,8,5,2] [] Required := by
  refine collision 7 10 10 13 30 ?_
  decide +kernel

theorem step40990 : Forces 15 137 17 [1,3,0,12,16,6,14,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step42202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40991 : Forces 15 137 17 [1,3,0,12,0,6,14,11,10,9,16,8,5,2] [] Required := by
  refine collision 5 8 10 14 31 ?_
  decide +kernel

theorem step39175 : Forces 15 137 16 [1,3,0,12,0,6,14,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step40988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40989⟩, True.intro⟩, step40990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36530 : Forces 15 137 15 [1,3,0,12,0,6,14,11,10,9,0,8,5,2] [] Required := by
  refine advance 11 14 ?_ step39175
  decide +kernel

theorem step36531 : Forces 15 137 15 [1,3,0,12,0,6,0,11,10,9,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step31096 : Forces 15 137 14 [1,3,0,12,0,6,0,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step36527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36528⟩, True.intro⟩, step36529⟩, True.intro⟩, step36530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36531⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21997 : Forces 15 137 13 [1,3,0,12,0,6,0,11,10,9,0,8,5,2] [] Required := by
  refine advance 11 13 ?_ step31096
  decide +kernel

theorem step21998 : Forces 15 137 13 [1,3,0,0,12,6,0,11,10,9,0,8,5,2] [] Required := by
  refine priced 33 [(2,p 0x3a72d4396918b41528e612729134618830c2),(1,p 0x64b5a888e730b1c318818c2),(1,p 0xb5ac88e730b1c318818c2),(1,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step21999 : Forces 15 137 13 [1,3,0,0,0,6,12,11,10,9,0,8,5,2] [] Required := by
  refine priced 10004 [(345,p 0xe9cb50e5a462d04d134618830c2),(460,p 0x74e5a85ad244d24418820c2),(1034,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step22000 : Forces 15 137 13 [1,3,0,0,0,6,0,11,10,9,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step11882 : Forces 15 137 12 [1,3,0,0,0,6,0,11,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step21995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21996⟩, step21997⟩, step21998⟩, True.intro⟩, step21999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step22000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11883 : Forces 15 137 12 [1,3,0,0,0,6,0,0,10,9,11,8,5,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step5224 : Forces 15 137 11 [1,3,0,0,0,6,0,0,10,9,0,8,5,2] [] Required := by
  refine splitGap ?_ step11877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11878⟩, step11879⟩, step11880⟩, True.intro⟩, step11881⟩, step11882⟩, True.intro⟩, True.intro⟩, step11883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5225 : Forces 15 137 11 [1,3,0,0,0,6,0,0,0,9,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x32baa49cc44f34518828c2),(2,p 0x2eaa641cc3cd24418820c2),(2,p 0x2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step2372 : Forces 15 137 10 [1,3,0,0,0,6,0,0,0,0,9,8,5,2] [] Required := by
  refine priced 9 [(1,p 0xcaeaa641cc3cd24418820c2),(1,p 0xbaa9a239cc34d1c318818c2)] ?_
  decide +kernel

theorem step1479 : Forces 15 137 9 [1,3,0,0,0,0,6,0,0,0,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0xebaeb2b94839344f34518828c2),(2,p 0xebabaea9283913cd24418820c2),(2,p 0xeaeaaa990838f3491c318818c2)] ?_
  decide +kernel

theorem step1480 : Forces 15 137 9 [1,3,8,0,0,0,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x195d54c84206962108)] ?_
  decide +kernel

theorem step2373 : Forces 15 137 10 [1,3,0,8,0,0,6,0,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c9a2394834518828c2),(2,p 0x75d5d754941c89e314824418820c2),(2,p 0x1d5d555321071e314a1c318818c2)] ?_
  decide +kernel

theorem step2374 : Forces 15 137 10 [1,3,9,8,0,0,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(98,p 0x3aebaeae5a0e5531ca40e51862883142),(20,p 0x3aebaeae520e4d31ca40e51862883142),(98,p 0x3aebadae520e4d31ca40e51862883142),(19,p 0x3aebadae520e4d118a40c51862883142),(196,p 0x3aebabae520e4d118a40c51852882942),(157,p 0x3aebabaa520e4d118a40c51852882942),(373,p 0xebabaea9283913c52902946),(215,p 0x1d65755321071e314a),(275,p 0x1d5d755321071e314a),(39,p 0x6d755321081a294a),(118,p 0x65755321081a294a)] ?_
  decide +kernel

theorem step2375 : Forces 15 137 10 [1,3,0,8,9,0,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 10003 [(128,p 0x3aebacae520e4c8314418834518828c2),(641,p 0x3aebacae520e4c8314398834518828c2),(128,p 0x3aeb2baa520e4c831439882c518828c2),(129,p 0x3aeaeaaa4a0e44731439882c518828c2),(128,p 0x1ac6154c8420318c),(128,p 0x318c264210)] ?_
  decide +kernel

theorem step5226 : Forces 15 137 11 [1,3,0,8,0,9,6,0,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebacae520e250622394834518828c2),(2,p 0x3aeaebaa4a0e21061e314824418820c2),(2,p 0x7575554c841c314a1c318818c2)] ?_
  decide +kernel

theorem step5227 : Forces 15 137 11 [1,3,10,8,0,9,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x1d5d755321071a2948)] ?_
  decide +kernel

theorem step5228 : Forces 15 137 11 [1,3,0,8,10,9,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 10004 [(164,p 0x1d75d7572907148309414420834618830c2),(164,p 0xebaeb2b948389418420a34518828c2),(164,p 0x75d7595ca41c4a0c34518828c2),(164,p 0x75d75754a41c4a0c2c518828c2),(109,p 0x75d65754a41c4a0c2c518828c2),(55,p 0x75d65754a41c4a0c24418820c2),(328,p 0x75d5d554941c420c24418820c2),(163,p 0xc630aa64210)] ?_
  decide +kernel

theorem step5229 : Forces 15 137 11 [1,3,0,8,0,9,6,10,0,0,0,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x1d75d64b4a0524e292622414834518828c2),(454,p 0xebabae525025271e314824418820c2),(455,p 0xebabaa525025271e314824418820c2)] ?_
  decide +kernel

theorem step11884 : Forces 15 137 12 [1,3,0,8,0,9,6,0,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step11885 : Forces 15 137 12 [1,3,11,8,0,9,6,0,10,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step11886 : Forces 15 137 12 [1,3,0,8,11,9,6,0,10,0,0,0,5,2] [] Required := by
  refine priced 9998 [(244,p 0xebae9ca4992d0714830a4144a083c718838c2),(81,p 0xebae9ca495290714830941442083c718838c2),(244,p 0xebae9ca495290714830941442083c618830c2),(325,p 0x3aeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step11887 : Forces 15 137 12 [1,3,0,8,0,9,6,11,10,0,0,0,5,2] [] Required := by
  refine priced 9996 [(222,p 0xebae9ca48c5205a8e29462a49483c718838c2),(1111,p 0x3aeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step22001 : Forces 15 137 13 [1,3,0,8,0,9,6,0,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22002 : Forces 15 137 13 [1,3,12,8,0,9,6,0,10,11,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step22003 : Forces 15 137 13 [1,3,0,8,12,9,6,0,10,11,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step22004 : Forces 15 137 13 [1,3,0,8,0,9,6,12,10,11,0,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d74e5a86ad22d6826414834618830c2),(750,p 0xeba62d42d691e314824418820c2),(250,p 0x7592d6a1e314824418820c2)] ?_
  decide +kernel

theorem step22005 : Forces 15 137 13 [1,3,0,8,0,9,6,0,10,11,12,0,5,2] [] Required := by
  refine priced 10005 [(156,p 0x74e62c731439892e5a0e29062641483c718838c2),(157,p 0x74e62c731439892e5a0e29062641483c618830c2),(625,p 0x3a7316318a2a4a0e21061e314824418820c2),(312,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step31097 : Forces 15 137 14 [1,3,0,8,0,9,6,0,10,11,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31098 : Forces 15 137 14 [1,3,13,8,0,9,6,0,10,11,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step31099 : Forces 15 137 14 [1,3,0,8,13,9,6,0,10,11,0,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step31100 : Forces 15 137 14 [1,3,0,8,0,9,6,13,10,11,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step31101 : Forces 15 137 14 [1,3,0,8,0,9,6,0,10,11,13,12,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22006 : Forces 15 137 13 [1,3,0,8,0,9,6,0,10,11,0,12,5,2] [] Required := by
  refine splitGap ?_ step31097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31098⟩, True.intro⟩, step31099⟩, True.intro⟩, True.intro⟩, step31100⟩, True.intro⟩, True.intro⟩, step31101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11888 : Forces 15 137 12 [1,3,0,8,0,9,6,0,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step22001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22002⟩, True.intro⟩, step22003⟩, True.intro⟩, True.intro⟩, step22004⟩, True.intro⟩, True.intro⟩, step22005⟩, step22006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11889 : Forces 15 137 12 [1,3,0,8,0,9,6,0,10,0,11,0,5,2] [] Required := by
  refine priced 10003 [(192,p 0xe9cc59d39492e5a0e29062641483c618830c2),(193,p 0xe9cc59d39492e520e290622394834618830c2),(96,p 0xe9cc5992d492a4a0e25061e394824418820c2),(96,p 0xe9cc5992d492a4a0e21061e314824418820c2),(577,p 0xe9cc5972d492a4a0e21061e314824418820c2),(96,p 0xe9cc5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22007 : Forces 15 137 13 [1,3,0,8,0,9,6,0,10,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22008 : Forces 15 137 13 [1,3,12,8,0,9,6,0,10,0,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22009 : Forces 15 137 13 [1,3,0,8,12,9,6,0,10,0,0,11,5,2] [] Required := by
  refine priced 10000 [(175,p 0x3ae9ca497290714830941442083c718838c2),(351,p 0x3ae9ca4972907148309414420834618830c2),(527,p 0xeae5a9254941c420c24418820c2)] ?_
  decide +kernel

theorem step22010 : Forces 15 137 13 [1,3,0,8,0,9,6,12,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step31102 : Forces 15 137 14 [1,3,0,8,0,9,6,0,10,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31103 : Forces 15 137 14 [1,3,13,8,0,9,6,0,10,12,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step31104 : Forces 15 137 14 [1,3,0,8,13,9,6,0,10,12,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step31105 : Forces 15 137 14 [1,3,0,8,0,9,6,13,10,12,0,11,5,2] [] Required := by
  refine priced 10002 [(119,p 0x74e5a86ad22d6826414834618830c2),(1071,p 0x3a62d42d691e394824418820c2),(358,p 0x192d6a1e314824418820c2)] ?_
  decide +kernel

theorem step31106 : Forces 15 137 14 [1,3,0,8,0,9,6,0,10,12,13,11,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22011 : Forces 15 137 13 [1,3,0,8,0,9,6,0,10,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step31102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31103⟩, True.intro⟩, step31104⟩, True.intro⟩, True.intro⟩, step31105⟩, True.intro⟩, True.intro⟩, step31106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22012 : Forces 15 137 13 [1,3,0,8,0,9,6,0,10,0,12,11,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1d2d492a4a0e25061e394824418820c2),(1111,p 0x192d49264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step11890 : Forces 15 137 12 [1,3,0,8,0,9,6,0,10,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step22007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22008⟩, True.intro⟩, step22009⟩, True.intro⟩, True.intro⟩, step22010⟩, True.intro⟩, step22011⟩, step22012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5230 : Forces 15 137 11 [1,3,0,8,0,9,6,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step11884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11885⟩, True.intro⟩, step11886⟩, True.intro⟩, True.intro⟩, step11887⟩, True.intro⟩, step11888⟩, step11889⟩, step11890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11891 : Forces 15 137 12 [1,3,0,8,0,9,6,0,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step11892 : Forces 15 137 12 [1,3,11,8,0,9,6,0,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step11893 : Forces 15 137 12 [1,3,0,8,11,9,6,0,0,10,0,0,5,2] [] Required := by
  refine priced 68 [(1,p 0xeba72d4757290714830a4144a083c718838c2),(1,p 0xeba72d4657290714830941442083c618830c2),(4,p 0x75d396a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step11894 : Forces 15 137 12 [1,3,0,8,0,9,6,11,0,10,0,0,5,2] [] Required := by
  refine priced 9999 [(56,p 0xeba72d46cb4a05a4e29262641483c618830c2),(506,p 0xeba72d45ca4a0524e25262239482c518828c2),(337,p 0xeba62d45ca4a0524e25261e394824418820c2),(337,p 0x75d2d6a2e525025271e314824418820c2),(112,p 0x7592d6a2a4a5025271a294824418820c2)] ?_
  decide +kernel

theorem step22013 : Forces 15 137 13 [1,3,0,8,0,9,6,0,11,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22014 : Forces 15 137 13 [1,3,12,8,0,9,6,0,11,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step22015 : Forces 15 137 13 [1,3,0,8,12,9,6,0,11,10,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step22016 : Forces 15 137 13 [1,3,0,8,0,9,6,12,11,10,0,0,5,2] [] Required := by
  refine priced 9996 [(333,p 0x1d74e5a86ad22d6826414834618830c2),(750,p 0xeba62d42d691e314824418820c2),(250,p 0x7592d6a1e314824418820c2)] ?_
  decide +kernel

theorem step22017 : Forces 15 137 13 [1,3,0,8,0,9,6,0,11,10,12,0,5,2] [] Required := by
  refine priced 10005 [(156,p 0x74e62c731439892e5a0e29062641483c718838c2),(157,p 0x74e62c731439892e5a0e29062641483c618830c2),(625,p 0x3a7316318a2a4a0e21061e314824418820c2),(312,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step31107 : Forces 15 137 14 [1,3,0,8,0,9,6,0,11,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31108 : Forces 15 137 14 [1,3,13,8,0,9,6,0,11,10,0,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step31109 : Forces 15 137 14 [1,3,0,8,13,9,6,0,11,10,0,12,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step31110 : Forces 15 137 14 [1,3,0,8,0,9,6,13,11,10,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step31111 : Forces 15 137 14 [1,3,0,8,0,9,6,0,11,10,13,12,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22018 : Forces 15 137 13 [1,3,0,8,0,9,6,0,11,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step31107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31108⟩, True.intro⟩, step31109⟩, True.intro⟩, True.intro⟩, step31110⟩, True.intro⟩, True.intro⟩, step31111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11895 : Forces 15 137 12 [1,3,0,8,0,9,6,0,11,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step22013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22014⟩, True.intro⟩, step22015⟩, True.intro⟩, True.intro⟩, step22016⟩, True.intro⟩, True.intro⟩, step22017⟩, step22018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11896 : Forces 15 137 12 [1,3,0,8,0,9,6,0,0,10,11,0,5,2] [] Required := by
  refine priced 9997 [(111,p 0xe9cc58e628eae5a0e2d062641483c718838c2),(111,p 0xe9cc58e628eae5a0e29062241483c718838c2),(222,p 0xe9cc58e628bae520e25062239482c518828c2),(667,p 0xe9cc58c628baa4a0e21061e314824418820c2),(111,p 0x74e62cbaa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22019 : Forces 15 137 13 [1,3,0,8,0,9,6,0,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step22020 : Forces 15 137 13 [1,3,12,8,0,9,6,0,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step22021 : Forces 15 137 13 [1,3,0,8,12,9,6,0,0,10,0,11,5,2] [] Required := by
  refine priced 10005 [(435,p 0x3a72d4757290714830941442083c618830c2),(217,p 0x1d396a32b948389418420a34518828c2),(218,p 0x1d396a2ea948389418420a34518828c2)] ?_
  decide +kernel

theorem step22022 : Forces 15 137 13 [1,3,0,8,0,9,6,12,0,10,0,11,5,2] [] Required := by
  refine collision 6 8 11 14 18 ?_
  decide +kernel

theorem step31112 : Forces 15 137 14 [1,3,0,8,0,9,6,0,12,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step31113 : Forces 15 137 14 [1,3,13,8,0,9,6,0,12,10,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step31114 : Forces 15 137 14 [1,3,0,8,13,9,6,0,12,10,0,11,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step31115 : Forces 15 137 14 [1,3,0,8,0,9,6,13,12,10,0,11,5,2] [] Required := by
  refine priced 10002 [(119,p 0x74e5a86ad22d6826414834618830c2),(1071,p 0x3a62d42d691e394824418820c2),(358,p 0x192d6a1e314824418820c2)] ?_
  decide +kernel

theorem step31116 : Forces 15 137 14 [1,3,0,8,0,9,6,0,12,10,13,11,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22023 : Forces 15 137 13 [1,3,0,8,0,9,6,0,12,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step31112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31113⟩, True.intro⟩, step31114⟩, True.intro⟩, True.intro⟩, step31115⟩, True.intro⟩, True.intro⟩, step31116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22024 : Forces 15 137 13 [1,3,0,8,0,9,6,0,0,10,12,11,5,2] [] Required := by
  refine priced 10001 [(611,p 0xcae520e250622394834518828c2),(534,p 0xbaa4a0e21061e314824418820c2),(76,p 0x174c941c394a1c318818c2),(77,p 0x134c841c314a1c318818c2),(76,p 0x4c9420314a1c318818c2)] ?_
  decide +kernel

theorem step11897 : Forces 15 137 12 [1,3,0,8,0,9,6,0,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step22019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22020⟩, True.intro⟩, step22021⟩, True.intro⟩, True.intro⟩, step22022⟩, step22023⟩, True.intro⟩, step22024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5231 : Forces 15 137 11 [1,3,0,8,0,9,6,0,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step11891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11892⟩, True.intro⟩, step11893⟩, True.intro⟩, True.intro⟩, step11894⟩, step11895⟩, True.intro⟩, step11896⟩, step11897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5232 : Forces 15 137 11 [1,3,0,8,0,9,6,0,0,0,10,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1d398b3aeae5a0e29062641483c718838c2),(3,p 0x1d398b32baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step5233 : Forces 15 137 11 [1,3,0,8,0,9,6,0,0,0,0,10,5,2] [] Required := by
  refine collision 5 7 11 13 15 ?_
  decide +kernel

theorem step2376 : Forces 15 137 10 [1,3,0,8,0,9,6,0,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5227⟩, True.intro⟩, step5228⟩, True.intro⟩, True.intro⟩, step5229⟩, step5230⟩, step5231⟩, step5232⟩, step5233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2377 : Forces 15 137 10 [1,3,0,8,0,0,6,9,0,0,0,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x3aebab96940a49c9a239482c518828c2),(666,p 0x3aeaea94940a49c89e314824418820c2)] ?_
  decide +kernel

end Pure15L137
