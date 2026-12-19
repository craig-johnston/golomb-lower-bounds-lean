import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32967 : Forces 14 118 11 [1,3,0,0,0,0,8,0,6,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b94839344f34518828c2),(2,p 0x6cd5a8a9283913cd24418820c2),(2,p 0xd5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step32968 : Forces 14 118 11 [1,3,10,0,0,0,8,0,6,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884206962108)] ?_
  decide +kernel

theorem step62796 : Forces 14 118 12 [1,3,0,10,0,0,8,0,6,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a2394834518828c2),(2,p 0x366ad454941c89e314824418820c2),(2,p 0x1ab59321071e314a1c318818c2)] ?_
  decide +kernel

theorem step62797 : Forces 14 118 12 [1,3,11,10,0,0,8,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step62798 : Forces 14 118 12 [1,3,0,10,11,0,8,0,6,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step108978 : Forces 14 118 13 [1,3,0,10,0,11,8,0,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108979 : Forces 14 118 13 [1,3,12,10,0,11,8,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step108980 : Forces 14 118 13 [1,3,0,10,12,11,8,0,6,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step148099 : Forces 14 118 14 [1,3,0,10,0,11,8,12,6,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step148100 : Forces 14 118 14 [1,3,13,10,0,11,8,12,6,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step148101 : Forces 14 118 14 [1,3,0,10,13,11,8,12,6,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step148102 : Forces 14 118 14 [1,3,0,10,0,11,8,12,6,9,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step108981 : Forces 14 118 13 [1,3,0,10,0,11,8,12,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step148099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148100⟩, True.intro⟩, step148101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108982 : Forces 14 118 13 [1,3,0,10,0,11,8,0,6,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62799 : Forces 14 118 12 [1,3,0,10,0,11,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108979⟩, True.intro⟩, step108980⟩, True.intro⟩, True.intro⟩, step108981⟩, True.intro⟩, True.intro⟩, step108982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62800 : Forces 14 118 12 [1,3,0,10,0,0,8,11,6,9,0,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1b356a1ab48b5a0aa239482c518828c2),(119,p 0x1b356a1ab48b5a09a231482c518828c2),(119,p 0x6cb5a889a294824418820c2),(239,p 0x1a294a1c318818c2)] ?_
  decide +kernel

theorem step62801 : Forces 14 118 12 [1,3,0,10,0,0,8,0,6,9,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step32969 : Forces 14 118 11 [1,3,0,10,0,0,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step62796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62797⟩, True.intro⟩, step62798⟩, step62799⟩, True.intro⟩, step62800⟩, True.intro⟩, True.intro⟩, step62801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62802 : Forces 14 118 12 [1,3,0,0,10,0,8,0,6,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step62803 : Forces 14 118 12 [1,3,11,0,10,0,8,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step62804 : Forces 14 118 12 [1,3,0,11,10,0,8,0,6,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step108983 : Forces 14 118 13 [1,3,0,0,10,11,8,0,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step108984 : Forces 14 118 13 [1,3,12,0,10,11,8,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step108985 : Forces 14 118 13 [1,3,0,12,10,11,8,0,6,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step108986 : Forces 14 118 13 [1,3,0,0,10,11,8,12,6,9,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad4356916b40f2c518828c2),(477,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step108987 : Forces 14 118 13 [1,3,0,0,10,11,8,0,6,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62805 : Forces 14 118 12 [1,3,0,0,10,11,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108984⟩, step108985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108986⟩, True.intro⟩, True.intro⟩, step108987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62806 : Forces 14 118 12 [1,3,0,0,10,0,8,11,6,9,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a92628f2c518828c2),(527,p 0xd9ab50d5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step62807 : Forces 14 118 12 [1,3,0,0,10,0,8,0,6,9,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step32970 : Forces 14 118 11 [1,3,0,0,10,0,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step62802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62803⟩, step62804⟩, True.intro⟩, step62805⟩, True.intro⟩, step62806⟩, True.intro⟩, True.intro⟩, step62807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62808 : Forces 14 118 12 [1,3,0,0,0,10,8,0,6,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step62809 : Forces 14 118 12 [1,3,11,0,0,10,8,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step108988 : Forces 14 118 13 [1,3,0,11,0,10,8,0,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108989 : Forces 14 118 13 [1,3,12,11,0,10,8,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step108990 : Forces 14 118 13 [1,3,0,11,12,10,8,0,6,9,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step108991 : Forces 14 118 13 [1,3,0,11,0,10,8,12,6,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108992 : Forces 14 118 13 [1,3,0,11,0,10,8,0,6,9,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step62810 : Forces 14 118 12 [1,3,0,11,0,10,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108989⟩, True.intro⟩, step108990⟩, True.intro⟩, True.intro⟩, step108991⟩, True.intro⟩, True.intro⟩, step108992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108993 : Forces 14 118 13 [1,3,0,0,11,10,8,0,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step108994 : Forces 14 118 13 [1,3,12,0,11,10,8,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step108995 : Forces 14 118 13 [1,3,0,12,11,10,8,0,6,9,0,5,2] [] Required := by
  refine priced 10000 [(270,p 0xd9ab50d5a4b94838a418420a34518828c2),(271,p 0xd9ab50d5a4a94838a418420a2c518828c2),(540,p 0x6cd5a86ad254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step108996 : Forces 14 118 13 [1,3,0,0,11,10,8,12,6,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108997 : Forces 14 118 13 [1,3,0,0,11,10,8,0,6,9,12,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step62811 : Forces 14 118 12 [1,3,0,0,11,10,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108994⟩, step108995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108996⟩, True.intro⟩, True.intro⟩, step108997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62812 : Forces 14 118 12 [1,3,0,0,0,10,8,11,6,9,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0xd9ab50d5a45ad044f2c518828c2),(477,p 0x5ad62c91c318818c2)] ?_
  decide +kernel

theorem step62813 : Forces 14 118 12 [1,3,0,0,0,10,8,0,6,9,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32971 : Forces 14 118 11 [1,3,0,0,0,10,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step62808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62809⟩, step62810⟩, step62811⟩, True.intro⟩, True.intro⟩, step62812⟩, True.intro⟩, True.intro⟩, step62813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32972 : Forces 14 118 11 [1,3,0,0,0,0,8,10,6,9,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x366ad4356916b41544f2c518828c2),(333,p 0x366ad4356916b41544d2c518828c2),(333,p 0xd2c91c318818c2)] ?_
  decide +kernel

theorem step32973 : Forces 14 118 11 [1,3,0,0,0,0,8,0,6,9,10,5,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step17566 : Forces 14 118 10 [1,3,0,0,0,0,8,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step32967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32968⟩, step32969⟩, step32970⟩, step32971⟩, True.intro⟩, step32972⟩, True.intro⟩, True.intro⟩, step32973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32974 : Forces 14 118 11 [1,3,0,0,0,0,8,0,6,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step32975 : Forces 14 118 11 [1,3,10,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step62814 : Forces 14 118 12 [1,3,0,10,0,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step62815 : Forces 14 118 12 [1,3,11,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step108998 : Forces 14 118 13 [1,3,0,10,11,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step108999 : Forces 14 118 13 [1,3,12,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step148103 : Forces 14 118 14 [1,3,0,10,11,12,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step148104 : Forces 14 118 14 [1,3,13,10,11,12,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step148105 : Forces 14 118 14 [1,3,0,10,11,12,8,13,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148106 : Forces 14 118 14 [1,3,0,10,11,12,8,0,6,13,9,5,2] [] Required := by
  refine collision 3 6 8 12 33 ?_
  decide +kernel

theorem step109000 : Forces 14 118 13 [1,3,0,10,11,12,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148105⟩, True.intro⟩, step148106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148107 : Forces 14 118 14 [1,3,0,10,11,0,8,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step148108 : Forces 14 118 14 [1,3,13,10,11,0,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step148109 : Forces 14 118 14 [1,3,0,10,11,13,8,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step148110 : Forces 14 118 14 [1,3,0,10,11,0,8,12,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step109001 : Forces 14 118 13 [1,3,0,10,11,0,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148108⟩, True.intro⟩, True.intro⟩, step148109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109002 : Forces 14 118 13 [1,3,0,10,11,0,8,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step62816 : Forces 14 118 12 [1,3,0,10,11,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108999⟩, True.intro⟩, True.intro⟩, step109000⟩, True.intro⟩, step109001⟩, True.intro⟩, step109002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109003 : Forces 14 118 13 [1,3,0,10,0,11,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step109004 : Forces 14 118 13 [1,3,12,10,0,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step148111 : Forces 14 118 14 [1,3,0,10,12,11,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step148112 : Forces 14 118 14 [1,3,13,10,12,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step148113 : Forces 14 118 14 [1,3,0,10,12,11,8,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step148114 : Forces 14 118 14 [1,3,0,10,12,11,8,0,6,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step109005 : Forces 14 118 13 [1,3,0,10,12,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148113⟩, True.intro⟩, step148114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148115 : Forces 14 118 14 [1,3,0,10,0,11,8,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step148116 : Forces 14 118 14 [1,3,13,10,0,11,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step177078 : Forces 14 118 16 [1,3,0,10,13,11,8,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177079 : Forces 14 118 16 [1,3,15,10,13,11,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step177080 : Forces 14 118 16 [1,3,0,10,13,11,8,12,6,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step167070 : Forces 14 118 15 [1,3,0,10,13,11,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step177078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148117 : Forces 14 118 14 [1,3,0,10,13,11,8,12,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step167070
  decide +kernel

theorem step148118 : Forces 14 118 14 [1,3,0,10,0,11,8,12,6,13,9,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step109006 : Forces 14 118 13 [1,3,0,10,0,11,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148116⟩, True.intro⟩, step148117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109007 : Forces 14 118 13 [1,3,0,10,0,11,8,0,6,12,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step62817 : Forces 14 118 12 [1,3,0,10,0,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step109003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109004⟩, True.intro⟩, step109005⟩, True.intro⟩, True.intro⟩, step109006⟩, True.intro⟩, step109007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109008 : Forces 14 118 13 [1,3,0,10,0,0,8,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step109009 : Forces 14 118 13 [1,3,12,10,0,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step148119 : Forces 14 118 14 [1,3,0,10,12,0,8,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step148120 : Forces 14 118 14 [1,3,13,10,12,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step148121 : Forces 14 118 14 [1,3,0,10,12,13,8,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step148122 : Forces 14 118 14 [1,3,0,10,12,0,8,11,6,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step109010 : Forces 14 118 13 [1,3,0,10,12,0,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148120⟩, True.intro⟩, True.intro⟩, step148121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148123 : Forces 14 118 14 [1,3,0,10,0,12,8,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step148124 : Forces 14 118 14 [1,3,13,10,0,12,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step148125 : Forces 14 118 14 [1,3,0,10,13,12,8,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step148126 : Forces 14 118 14 [1,3,0,10,0,12,8,11,6,13,9,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step109011 : Forces 14 118 13 [1,3,0,10,0,12,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148124⟩, True.intro⟩, step148125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109012 : Forces 14 118 13 [1,3,0,10,0,0,8,11,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step62818 : Forces 14 118 12 [1,3,0,10,0,0,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step109008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109009⟩, True.intro⟩, step109010⟩, step109011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62819 : Forces 14 118 12 [1,3,0,10,0,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c9a239482c518828c2),(357,p 0x4c941c89e294824418820c2),(358,p 0x4c941c89e294824318818c2)] ?_
  decide +kernel

theorem step32976 : Forces 14 118 11 [1,3,0,10,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step62814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62815⟩, True.intro⟩, step62816⟩, step62817⟩, True.intro⟩, step62818⟩, True.intro⟩, step62819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62820 : Forces 14 118 12 [1,3,0,0,10,0,8,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step62821 : Forces 14 118 12 [1,3,11,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step109013 : Forces 14 118 13 [1,3,0,11,10,0,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step109014 : Forces 14 118 13 [1,3,12,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step148127 : Forces 14 118 14 [1,3,0,11,10,12,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step148128 : Forces 14 118 14 [1,3,13,11,10,12,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step148129 : Forces 14 118 14 [1,3,0,11,10,12,8,13,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step148130 : Forces 14 118 14 [1,3,0,11,10,12,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step109015 : Forces 14 118 13 [1,3,0,11,10,12,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148129⟩, True.intro⟩, step148130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148131 : Forces 14 118 14 [1,3,0,11,10,0,8,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step148132 : Forces 14 118 14 [1,3,13,11,10,0,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step148133 : Forces 14 118 14 [1,3,0,11,10,13,8,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step148134 : Forces 14 118 14 [1,3,0,11,10,0,8,12,6,13,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step109016 : Forces 14 118 13 [1,3,0,11,10,0,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148132⟩, True.intro⟩, True.intro⟩, step148133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109017 : Forces 14 118 13 [1,3,0,11,10,0,8,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step62822 : Forces 14 118 12 [1,3,0,11,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step109013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109014⟩, True.intro⟩, True.intro⟩, step109015⟩, True.intro⟩, step109016⟩, True.intro⟩, step109017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109018 : Forces 14 118 13 [1,3,0,0,10,11,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step109019 : Forces 14 118 13 [1,3,12,0,10,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step148135 : Forces 14 118 14 [1,3,0,12,10,11,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step148136 : Forces 14 118 14 [1,3,13,12,10,11,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step148137 : Forces 14 118 14 [1,3,0,12,10,11,8,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step148138 : Forces 14 118 14 [1,3,0,12,10,11,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step109020 : Forces 14 118 13 [1,3,0,12,10,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148137⟩, True.intro⟩, step148138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148139 : Forces 14 118 14 [1,3,0,0,10,11,8,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step148140 : Forces 14 118 14 [1,3,13,0,10,11,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step177081 : Forces 14 118 16 [1,3,0,13,10,11,8,12,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177082 : Forces 14 118 16 [1,3,15,13,10,11,8,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step177083 : Forces 14 118 16 [1,3,0,13,10,11,8,12,6,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step167071 : Forces 14 118 15 [1,3,0,13,10,11,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step177081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148141 : Forces 14 118 14 [1,3,0,13,10,11,8,12,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step167071
  decide +kernel

theorem step148142 : Forces 14 118 14 [1,3,0,0,10,11,8,12,6,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step109021 : Forces 14 118 13 [1,3,0,0,10,11,8,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148140⟩, step148141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109022 : Forces 14 118 13 [1,3,0,0,10,11,8,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step62823 : Forces 14 118 12 [1,3,0,0,10,11,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step109018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109019⟩, step109020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109021⟩, True.intro⟩, step109022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109023 : Forces 14 118 13 [1,3,0,0,10,0,8,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step109024 : Forces 14 118 13 [1,3,12,0,10,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step148143 : Forces 14 118 14 [1,3,0,12,10,0,8,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step148144 : Forces 14 118 14 [1,3,13,12,10,0,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step177084 : Forces 14 118 16 [1,3,0,12,10,13,8,11,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177085 : Forces 14 118 16 [1,3,15,12,10,13,8,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step177086 : Forces 14 118 16 [1,3,0,12,10,13,8,11,6,15,9,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step167072 : Forces 14 118 15 [1,3,0,12,10,13,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step177084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148145 : Forces 14 118 14 [1,3,0,12,10,13,8,11,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step167072
  decide +kernel

theorem step148146 : Forces 14 118 14 [1,3,0,12,10,0,8,11,6,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step109025 : Forces 14 118 13 [1,3,0,12,10,0,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148144⟩, True.intro⟩, True.intro⟩, step148145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148146⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148147 : Forces 14 118 14 [1,3,0,0,10,12,8,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step148148 : Forces 14 118 14 [1,3,13,0,10,12,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step177087 : Forces 14 118 16 [1,3,0,13,10,12,8,11,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177088 : Forces 14 118 16 [1,3,15,13,10,12,8,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step177089 : Forces 14 118 16 [1,3,0,13,10,12,8,11,6,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step167073 : Forces 14 118 15 [1,3,0,13,10,12,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step177087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148149 : Forces 14 118 14 [1,3,0,13,10,12,8,11,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step167073
  decide +kernel

theorem step148150 : Forces 14 118 14 [1,3,0,0,10,12,8,11,6,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step109026 : Forces 14 118 13 [1,3,0,0,10,12,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148148⟩, step148149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148150⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109027 : Forces 14 118 13 [1,3,0,0,10,0,8,11,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step62824 : Forces 14 118 12 [1,3,0,0,10,0,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step109023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109024⟩, step109025⟩, True.intro⟩, step109026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62825 : Forces 14 118 12 [1,3,0,0,10,0,8,0,6,11,9,5,2] [] Required := by
  refine priced 10001 [(526,p 0x5ca41c990628f2c518828c2),(527,p 0x54941c88e628d2c418820c2),(526,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step32977 : Forces 14 118 11 [1,3,0,0,10,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step62820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62821⟩, step62822⟩, True.intro⟩, step62823⟩, True.intro⟩, step62824⟩, True.intro⟩, step62825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62826 : Forces 14 118 12 [1,3,0,0,0,10,8,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step62827 : Forces 14 118 12 [1,3,11,0,0,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step109028 : Forces 14 118 13 [1,3,0,11,0,10,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step109029 : Forces 14 118 13 [1,3,12,11,0,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step148151 : Forces 14 118 14 [1,3,0,11,12,10,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step148152 : Forces 14 118 14 [1,3,13,11,12,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step177090 : Forces 14 118 16 [1,3,0,11,12,10,8,13,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177091 : Forces 14 118 16 [1,3,15,11,12,10,8,13,6,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step177092 : Forces 14 118 16 [1,3,0,11,12,10,8,13,6,15,9,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step167074 : Forces 14 118 15 [1,3,0,11,12,10,8,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step177090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148153 : Forces 14 118 14 [1,3,0,11,12,10,8,13,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step167074
  decide +kernel

theorem step148154 : Forces 14 118 14 [1,3,0,11,12,10,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step109030 : Forces 14 118 13 [1,3,0,11,12,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148153⟩, True.intro⟩, step148154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109031 : Forces 14 118 13 [1,3,0,11,0,10,8,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step109032 : Forces 14 118 13 [1,3,0,11,0,10,8,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step62828 : Forces 14 118 12 [1,3,0,11,0,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step109028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109029⟩, True.intro⟩, step109030⟩, True.intro⟩, True.intro⟩, step109031⟩, True.intro⟩, step109032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109033 : Forces 14 118 13 [1,3,0,0,11,10,8,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step109034 : Forces 14 118 13 [1,3,12,0,11,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step148155 : Forces 14 118 14 [1,3,0,12,11,10,8,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step148156 : Forces 14 118 14 [1,3,13,12,11,10,8,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step148157 : Forces 14 118 14 [1,3,0,12,11,10,8,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step148158 : Forces 14 118 14 [1,3,0,12,11,10,8,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step109035 : Forces 14 118 13 [1,3,0,12,11,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148157⟩, True.intro⟩, step148158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109036 : Forces 14 118 13 [1,3,0,0,11,10,8,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step109037 : Forces 14 118 13 [1,3,0,0,11,10,8,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step62829 : Forces 14 118 12 [1,3,0,0,11,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step109033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109034⟩, step109035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109036⟩, True.intro⟩, step109037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109038 : Forces 14 118 13 [1,3,0,0,0,10,8,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step109039 : Forces 14 118 13 [1,3,12,0,0,10,8,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step148159 : Forces 14 118 14 [1,3,0,12,0,10,8,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step148160 : Forces 14 118 14 [1,3,13,12,0,10,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step148161 : Forces 14 118 14 [1,3,0,12,13,10,8,11,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step148162 : Forces 14 118 14 [1,3,0,12,0,10,8,11,6,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step109040 : Forces 14 118 13 [1,3,0,12,0,10,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148160⟩, True.intro⟩, step148161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148163 : Forces 14 118 14 [1,3,0,0,12,10,8,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step148164 : Forces 14 118 14 [1,3,13,0,12,10,8,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step148165 : Forces 14 118 14 [1,3,0,13,12,10,8,11,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step148166 : Forces 14 118 14 [1,3,0,0,12,10,8,11,6,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step109041 : Forces 14 118 13 [1,3,0,0,12,10,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step148163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step148164⟩, step148165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109042 : Forces 14 118 13 [1,3,0,0,0,10,8,11,6,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step62830 : Forces 14 118 12 [1,3,0,0,0,10,8,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step109038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109039⟩, step109040⟩, step109041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62831 : Forces 14 118 12 [1,3,0,0,0,10,8,0,6,11,9,5,2] [] Required := by
  refine priced 10002 [(517,p 0x5ca41c4a0c44f34518828c2),(62,p 0x54941c420c44f2c518828c2),(27,p 0x54941c420c3cd2c518828c2),(418,p 0x54941c420c3cd24418820c2),(27,p 0x264a0e3cd24418820c2),(10,p 0x26420e34d1c318818c2),(99,p 0x26420e34b1c318818c2),(285,p 0x26420e3491c318818c2),(79,p 0x1321071a48e18c4),(10,p 0x1121071648e18c4),(179,p 0x2108162108)] ?_
  decide +kernel

theorem step32978 : Forces 14 118 11 [1,3,0,0,0,10,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step62826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62827⟩, step62828⟩, step62829⟩, True.intro⟩, True.intro⟩, step62830⟩, True.intro⟩, step62831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32979 : Forces 14 118 11 [1,3,0,0,0,0,8,10,6,0,9,5,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step32980 : Forces 14 118 11 [1,3,0,0,0,0,8,0,6,10,9,5,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step17567 : Forces 14 118 10 [1,3,0,0,0,0,8,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step32974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32975⟩, step32976⟩, step32977⟩, step32978⟩, True.intro⟩, step32979⟩, True.intro⟩, step32980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17568 : Forces 14 118 10 [1,3,0,0,0,0,0,8,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step17569 : Forces 14 118 10 [1,3,9,0,0,0,0,8,6,0,0,5,2] [] Required := by
  refine priced 2 [(1,p 0x19294a1e6962108),(1,p 0x294a1e6962108)] ?_
  decide +kernel

end Pure14L118
