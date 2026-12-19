import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89298 : Forces 17 181 15 [1,3,0,0,0,0,10,0,8,12,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step89299 : Forces 17 181 15 [1,3,14,0,0,0,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084206962108)] ?_
  decide +kernel

theorem step111299 : Forces 17 181 16 [1,3,0,14,0,0,10,0,8,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step111300 : Forces 17 181 16 [1,3,15,14,0,0,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 29 ?_
  decide +kernel

theorem step111301 : Forces 17 181 16 [1,3,0,14,15,0,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 29 ?_
  decide +kernel

theorem step140609 : Forces 17 181 17 [1,3,0,14,0,15,10,0,8,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step140610 : Forces 17 181 17 [1,3,16,14,0,15,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step163984 : Forces 17 181 18 [1,3,0,14,16,15,10,0,8,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163985 : Forces 17 181 18 [1,3,17,14,16,15,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step163986 : Forces 17 181 18 [1,3,0,14,16,15,10,17,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step174512 : Forces 17 181 19 [1,3,0,14,16,15,10,0,8,12,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174513 : Forces 17 181 19 [1,3,18,14,16,15,10,0,8,12,9,17,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step174514 : Forces 17 181 19 [1,3,0,14,16,15,10,18,8,12,9,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step174515 : Forces 17 181 19 [1,3,0,14,16,15,10,0,8,12,9,17,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step163987 : Forces 17 181 18 [1,3,0,14,16,15,10,0,8,12,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163988 : Forces 17 181 18 [1,3,0,14,16,15,10,0,8,12,9,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step140611 : Forces 17 181 17 [1,3,0,14,16,15,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163987⟩, step163988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140612 : Forces 17 181 17 [1,3,0,14,0,15,10,16,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x2184e62c631431891e39482c518828c2),(666,p 0x10b66316318a1e314824418820c2),(667,p 0xc630294a)] ?_
  decide +kernel

theorem step140613 : Forces 17 181 17 [1,3,0,14,0,15,10,0,8,12,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step140614 : Forces 17 181 17 [1,3,0,14,0,15,10,0,8,12,9,0,16,6,5,2] [] Required := by
  refine collision 8 11 12 16 29 ?_
  decide +kernel

theorem step111302 : Forces 17 181 16 [1,3,0,14,0,15,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140610⟩, True.intro⟩, step140611⟩, True.intro⟩, True.intro⟩, step140612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140613⟩, step140614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111303 : Forces 17 181 16 [1,3,0,14,0,0,10,15,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x10c28316358a18c48c620aa639482c518828c2),(4,p 0x42d98c58c62889e294824418820c2),(2,p 0x318c1a294a)] ?_
  decide +kernel

theorem step111304 : Forces 17 181 16 [1,3,0,14,0,0,10,0,8,12,9,15,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x8506b073565ca41c99e39482c518828c2),(666,p 0x426b5854941c89e294824418820c2),(1334,p 0x1a294a)] ?_
  decide +kernel

theorem step111305 : Forces 17 181 16 [1,3,0,14,0,0,10,0,8,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step89300 : Forces 17 181 15 [1,3,0,14,0,0,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111300⟩, True.intro⟩, step111301⟩, step111302⟩, True.intro⟩, step111303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111304⟩, step111305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111306 : Forces 17 181 16 [1,3,0,0,14,0,10,0,8,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step111307 : Forces 17 181 16 [1,3,15,0,14,0,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step111308 : Forces 17 181 16 [1,3,0,15,14,0,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 29 ?_
  decide +kernel

theorem step111309 : Forces 17 181 16 [1,3,0,0,14,15,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 29 ?_
  decide +kernel

theorem step111310 : Forces 17 181 16 [1,3,0,0,14,0,10,15,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x8613d8b18c50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111311 : Forces 17 181 16 [1,3,0,0,14,0,10,0,8,12,9,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac6b545cb41c990628f2c518828c2),(666,p 0x6b5a4c841c78c628b1c318818c2),(667,p 0x6b5a21080c63091c318818c2),(1333,p 0x63182108)] ?_
  decide +kernel

theorem step111312 : Forces 17 181 16 [1,3,0,0,14,0,10,0,8,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step89301 : Forces 17 181 15 [1,3,0,0,14,0,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111307⟩, step111308⟩, True.intro⟩, step111309⟩, True.intro⟩, step111310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111311⟩, step111312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111313 : Forces 17 181 16 [1,3,0,0,0,14,10,0,8,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step111314 : Forces 17 181 16 [1,3,15,0,0,14,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step140615 : Forces 17 181 17 [1,3,0,15,0,14,10,0,8,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step140616 : Forces 17 181 17 [1,3,16,15,0,14,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step163989 : Forces 17 181 18 [1,3,0,15,16,14,10,0,8,12,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163990 : Forces 17 181 18 [1,3,17,15,16,14,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step163991 : Forces 17 181 18 [1,3,0,15,16,14,10,17,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x4309cc58c62863122c518828c2),(666,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step174516 : Forces 17 181 19 [1,3,0,15,16,14,10,0,8,12,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174517 : Forces 17 181 19 [1,3,18,15,16,14,10,0,8,12,9,17,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step174518 : Forces 17 181 19 [1,3,0,15,16,14,10,18,8,12,9,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step174519 : Forces 17 181 19 [1,3,0,15,16,14,10,0,8,12,9,17,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step163992 : Forces 17 181 18 [1,3,0,15,16,14,10,0,8,12,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174517⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163993 : Forces 17 181 18 [1,3,0,15,16,14,10,0,8,12,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step140617 : Forces 17 181 17 [1,3,0,15,16,14,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163992⟩, step163993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140618 : Forces 17 181 17 [1,3,0,15,0,14,10,16,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step140619 : Forces 17 181 17 [1,3,0,15,0,14,10,0,8,12,9,16,0,6,5,2] [] Required := by
  refine priced 9996 [(444,p 0x10a0d6106ac835441a932620e2d062a41483c718838c2),(889,p 0x1ad689420294a1c318818c2),(223,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step140620 : Forces 17 181 17 [1,3,0,15,0,14,10,0,8,12,9,0,16,6,5,2] [] Required := by
  refine collision 8 11 12 16 29 ?_
  decide +kernel

theorem step111315 : Forces 17 181 16 [1,3,0,15,0,14,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140616⟩, True.intro⟩, step140617⟩, True.intro⟩, True.intro⟩, step140618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140619⟩, step140620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111316 : Forces 17 181 16 [1,3,0,0,15,14,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 29 ?_
  decide +kernel

theorem step111317 : Forces 17 181 16 [1,3,0,0,0,14,10,15,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x861418b1ac50c62463104cf34618830c2),(555,p 0x216cc62c63143cb24418820c2)] ?_
  decide +kernel

theorem step111318 : Forces 17 181 16 [1,3,0,0,0,14,10,0,8,12,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step111319 : Forces 17 181 16 [1,3,0,0,0,14,10,0,8,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step89302 : Forces 17 181 15 [1,3,0,0,0,14,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111314⟩, step111315⟩, step111316⟩, True.intro⟩, True.intro⟩, step111317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111318⟩, step111319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89303 : Forces 17 181 15 [1,3,0,0,0,0,10,14,8,12,9,0,0,6,5,2] [] Required := by
  refine priced 34 [(1,p 0x2185062c6b14318918c4154cf34618830c2),(1,p 0x10c27316358a18c49344f34518828c2),(2,p 0x85b318b18c5113cb24418820c2)] ?_
  decide +kernel

theorem step89304 : Forces 17 181 15 [1,3,0,0,0,0,10,0,8,12,9,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58d6a8b96839344f2c518828c2),(666,p 0xd6b4990838f2c91c318818c2),(667,p 0x35ad10840d2c91c318818c2),(2000,p 0x6962108)] ?_
  decide +kernel

theorem step89305 : Forces 17 181 15 [1,3,0,0,0,0,10,0,8,12,9,0,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71541 : Forces 17 181 14 [1,3,0,0,0,0,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89299⟩, step89300⟩, step89301⟩, step89302⟩, True.intro⟩, step89303⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89304⟩, step89305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53150 : Forces 17 181 13 [1,3,0,0,0,0,10,0,8,12,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71541
  decide +kernel

theorem step53151 : Forces 17 181 13 [1,3,0,0,0,0,10,0,8,0,9,12,0,6,5,2] [] Required := by
  refine priced 25 [(2,p 0x8506b0835664c524b94839344f2c518828c2),(1,p 0x1ad697294912840f2c91c318818c2),(3,p 0x529421081a59218c6),(1,p 0x294a1a59218c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step53152 : Forces 17 181 13 [1,3,0,0,0,0,10,0,8,0,9,0,12,6,5,2] [] Required := by
  refine priced 10001 [(488,p 0x4283166cc524b96839344f2c518828c2),(488,p 0x3a63165cb52499283913cb24418820c2),(487,p 0x3663165ca524992838f3cb24318818c2),(244,p 0x6318294a10840d2c91c318818c2),(976,p 0xa5286962108)] ?_
  decide +kernel

theorem step11899 : Forces 17 181 11 [1,3,0,0,0,0,0,10,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(109,p 0x10c283166cc52462905d54d134618830c2),(383,p 0x10c283166cc52462905d54cf34618830c2),(218,p 0x10c2731664c5245a9055344d2c518828c2),(164,p 0x10b663165cb52452904d134b24418820c2),(110,p 0x10b263165cb52452904cf34b24418820c2),(54,p 0x6d9318b2e529244f3491c318818c2),(110,p 0x6cc63052943cd2c91c318818c2)] ?_
  decide +kernel

theorem step11900 : Forces 17 181 11 [1,3,0,0,0,0,0,0,8,10,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2279a59218c6)] ?_
  decide +kernel

theorem step11901 : Forces 17 181 11 [1,3,0,0,0,0,0,0,8,0,9,10,0,6,5,2] [] Required := by
  refine priced 10004 [(476,p 0x10a0d6106acd98a4995d54cf34618830c2),(318,p 0x10a0d6106acc98a4975533cf2c518828c2),(158,p 0xb94a4913cf2c91c318818c2),(159,p 0x14a5113cf2c91c318818c2),(159,p 0x14a5113cd2c91c318818c2),(159,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step11902 : Forces 17 181 11 [1,3,0,0,0,0,0,0,8,0,9,0,10,6,5,2] [] Required := by
  refine priced 10001 [(148,p 0x85062d098a4995d54cf34618830c2),(51,p 0x85062cd98a4975d544f34618830c2),(100,p 0x84f62cc98a4975d344f34518828c2),(244,p 0x84e62cc98a49755344f34518828c2),(99,p 0x84e62cc98a49755344f2c518828c2),(300,p 0x74c62cc96a4954d13cd24418820c2),(191,p 0x64c62cb94a49344f34b24318818c2),(4,p 0x64c62cb94a49344f34b1c318818c2),(4,p 0x64c62cb94a49144f34b1c318818c2),(144,p 0x64c62cb94a49144f3491c318818c2),(78,p 0x318c14a5113cd2c91c318818c2),(27,p 0x6318294a2279a59218c6)] ?_
  decide +kernel

theorem step11903 : Forces 17 181 11 [1,3,0,0,0,0,0,0,8,0,0,9,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2141ac42d98a4995d54cf34618830c2),(4,p 0x2141ac42d98a4975d544f34618830c2),(12,p 0x2141ac3ad98a49755344f34518828c2),(8,p 0x2135ac32c96a4954d13cb24418820c2),(4,p 0x35ad32b94a49144f3491c318818c2),(2,p 0xd6b4b94a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step11904 : Forces 17 181 11 [1,3,10,0,0,0,0,0,8,0,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step11905 : Forces 17 181 11 [1,3,0,10,0,0,0,0,8,0,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(141,p 0x10a0d6216cc524caeaa6394834618830c2),(141,p 0x10a0d62164c524baa99e394834518828c2),(141,p 0x10a0d61d64c524baa99e394834518828c2),(281,p 0x10a0d61b64c524baa99e394834518828c2),(141,p 0x10a0d61b64c524baa99e39482c518828c2),(141,p 0x10a0d61b64c524aa699e31482c518828c2),(141,p 0xb94a5113c631818c6),(563,p 0x5ca52889e318c),(141,p 0x17294a1e318c)] ?_
  decide +kernel

theorem step11906 : Forces 17 181 11 [1,3,0,0,10,0,0,0,8,0,0,9,0,6,5,2] [] Required := by
  refine priced 10000 [(204,p 0x10a0d6216cc524caea92628f34618830c2),(41,p 0x10a0d6216cc524baa992628f34618830c2),(612,p 0x10a0d61d64c524baa990628f2c518828c2),(41,p 0x10a0d61b64c524aa688e628d2c518828c2),(326,p 0x1ad69954a52489e68c62891c318818c2),(205,p 0x2e52943c631818c6)] ?_
  decide +kernel

theorem step53153 : Forces 17 181 13 [1,3,0,0,0,10,0,0,8,0,0,9,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d6216cc524cae51cc4cf34618830c2),(4,p 0x10a0d6216cc524bae51cc44f34618830c2),(12,p 0x10a0d61d6cc524baa49cc44f34518828c2),(8,p 0x109ad61964b524aa641cc3cb24418820c2),(4,p 0x1ad6995ca5248a239cc3491c318818c2),(2,p 0x1ad697294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step53154 : Forces 17 181 13 [1,3,12,0,0,10,0,0,8,0,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b4b94a5111ce7162108)] ?_
  decide +kernel

theorem step53155 : Forces 17 181 13 [1,3,0,12,0,10,0,0,8,0,0,9,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0eb262925d524e61e39482c518828c2),(1,p 0x5ca52888e738529418c6)] ?_
  decide +kernel

theorem step53156 : Forces 17 181 13 [1,3,0,0,12,10,0,0,8,0,0,9,0,6,5,2] [] Required := by
  refine priced 10003 [(324,p 0x8506b10b6629265728e612728f34618830c2),(417,p 0x8506b10b662925d528e612728f34618830c2),(92,p 0x735a65529492678e73091c318818c2),(93,p 0x735a5d529492278e73091c318818c2),(185,p 0x5d529492278e73091c318818c2),(46,p 0xa52839ce)] ?_
  decide +kernel

theorem step89306 : Forces 17 181 15 [1,3,0,0,0,10,12,0,8,0,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b10b6629264b41c520c4cf34618830c2),(4,p 0x8506b10b662925cb41c520c44f34618830c2),(12,p 0x8506b0eb662925ca41c4a0c44f34518828c2),(8,p 0x84d6b0cb25a9254941c420c3cb24418820c2),(4,p 0x6b5a657294922420e3491c318818c2),(2,p 0x6b5a5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step89307 : Forces 17 181 15 [1,3,14,0,0,10,12,0,8,0,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad2e52942108162108)] ?_
  decide +kernel

theorem step89308 : Forces 17 181 15 [1,3,0,14,0,10,12,0,8,0,0,9,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835875931492e520e25061e39482c518828c2),(1,p 0x17294a10840529418c6)] ?_
  decide +kernel

theorem step89309 : Forces 17 181 15 [1,3,0,0,14,10,12,0,8,0,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x42835875931492e520e250610828f2c518828c2),(476,p 0x42835875931492a520e250610828f2c518828c2),(477,p 0x6b5a65529491284091c318818c2),(952,p 0x2e5294)] ?_
  decide +kernel

theorem step89310 : Forces 17 181 15 [1,3,0,0,0,10,12,14,8,0,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step89311 : Forces 17 181 15 [1,3,0,0,0,10,12,0,8,14,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step111320 : Forces 17 181 16 [1,3,0,0,0,10,12,0,8,0,14,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step111321 : Forces 17 181 16 [1,3,15,0,0,10,12,0,8,0,14,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step140621 : Forces 17 181 17 [1,3,0,15,0,10,12,0,8,0,14,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step140622 : Forces 17 181 17 [1,3,16,15,0,10,12,0,8,0,14,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x10a0d60f6acc98a497250712830f18a40a51852882942),(3,p 0x14a508420294a)] ?_
  decide +kernel

theorem step140623 : Forces 17 181 17 [1,3,0,15,16,10,12,0,8,0,14,9,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b07b5664c524b948389418420a34518828c2),(1,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step140624 : Forces 17 181 17 [1,3,0,15,0,10,12,16,8,0,14,9,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x8506b07b5664c5245a9029472239482c518828c2),(1,p 0x42835835ab32629229481e31482c418820c2),(4,p 0x14a50529418c6)] ?_
  decide +kernel

theorem step163994 : Forces 17 181 18 [1,3,0,15,0,10,12,0,8,16,14,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163995 : Forces 17 181 18 [1,3,17,15,0,10,12,0,8,16,14,9,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5654941c4a0c3c62902946),(2,p 0x8420294a)] ?_
  decide +kernel

theorem step163996 : Forces 17 181 18 [1,3,0,15,17,10,12,0,8,16,14,9,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step163997 : Forces 17 181 18 [1,3,0,15,0,10,12,17,8,16,14,9,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 39 ?_
  decide +kernel

theorem step163998 : Forces 17 181 18 [1,3,0,15,0,10,12,0,8,16,14,9,17,6,5,2] [] Required := by
  refine collision 9 11 12 16 30 ?_
  decide +kernel

theorem step140625 : Forces 17 181 17 [1,3,0,15,0,10,12,0,8,16,14,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step163994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163995⟩, True.intro⟩, step163996⟩, True.intro⟩, True.intro⟩, step163997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140626 : Forces 17 181 17 [1,3,0,15,0,10,12,0,8,0,14,9,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step111322 : Forces 17 181 16 [1,3,0,15,0,10,12,0,8,0,14,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step140621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140622⟩, True.intro⟩, step140623⟩, True.intro⟩, True.intro⟩, step140624⟩, True.intro⟩, step140625⟩, True.intro⟩, True.intro⟩, step140626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111323 : Forces 17 181 16 [1,3,0,0,15,10,12,0,8,0,14,9,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d59b314932520e290612828f34618830c2),(370,p 0x1ad69529491084091c318818c2)] ?_
  decide +kernel

theorem step111324 : Forces 17 181 16 [1,3,0,0,0,10,12,15,8,0,14,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step111325 : Forces 17 181 16 [1,3,0,0,0,10,12,0,8,15,14,9,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step111326 : Forces 17 181 16 [1,3,0,0,0,10,12,0,8,0,14,9,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step89312 : Forces 17 181 15 [1,3,0,0,0,10,12,0,8,0,14,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step111320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111321⟩, step111322⟩, step111323⟩, True.intro⟩, True.intro⟩, step111324⟩, True.intro⟩, step111325⟩, True.intro⟩, True.intro⟩, step111326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89313 : Forces 17 181 15 [1,3,0,0,0,10,12,0,8,0,0,9,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x10b6629264b41c520c4cf34618830c2),(4,p 0x10b662925cb41c520c44f34618830c2),(12,p 0xeb662925ca41c4a0c44f34518828c2),(8,p 0xcb25a9254941c420c3cb24418820c2),(4,p 0x657294922420e3491c318818c2),(2,p 0x5ca52842102c91c318818c2)] ?_
  decide +kernel

theorem step71542 : Forces 17 181 14 [1,3,0,0,0,10,12,0,8,0,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step89306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89307⟩, step89308⟩, step89309⟩, True.intro⟩, True.intro⟩, step89310⟩, True.intro⟩, step89311⟩, step89312⟩, True.intro⟩, step89313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53157 : Forces 17 181 13 [1,3,0,0,0,10,12,0,8,0,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71542
  decide +kernel

theorem step53158 : Forces 17 181 13 [1,3,0,0,0,10,0,12,8,0,0,9,0,6,5,2] [] Required := by
  refine priced 10001 [(510,p 0x8506b10b6629231482e51cc4cf34618830c2),(63,p 0x8506b10b6629231482a51cc4cf34618830c2),(319,p 0x8506b0cb25a9229482649cc3cd24418820c2),(382,p 0x5ca52839ce2c91c318818c2),(64,p 0x17294a1218c6),(191,p 0xa5282108),(63,p 0x5294)] ?_
  decide +kernel

theorem step89314 : Forces 17 181 15 [1,3,0,0,0,10,0,0,8,12,0,9,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4cae51cc4cf34618830c2),(4,p 0x8506b109ab50c5a4bae51cc44f34618830c2),(12,p 0x8506b0e9ab50c5a4baa49cc44f34518828c2),(8,p 0x84d6b0c98b50b5a4aa641cc3cb24418820c2),(4,p 0x6b5a64b5a88a239cc3491c318818c2),(2,p 0x6b5a2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step89315 : Forces 17 181 15 [1,3,14,0,0,10,0,0,8,12,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5911ce7162108)] ?_
  decide +kernel

theorem step89316 : Forces 17 181 15 [1,3,0,14,0,10,0,0,8,12,0,9,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835874c5a862d25d524e61e39482c518828c2),(1,p 0xb5ac88e738529418c6)] ?_
  decide +kernel

theorem step89317 : Forces 17 181 15 [1,3,0,0,14,10,0,0,8,12,0,9,0,6,5,2] [] Required := by
  refine priced 10002 [(667,p 0x42835884d5a862d265528e612728f34618830c2),(166,p 0x42835864c5a862d255320e60e728d24418820c2),(334,p 0xb5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step111327 : Forces 17 181 16 [1,3,0,0,0,10,14,0,8,12,0,9,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step111328 : Forces 17 181 16 [1,3,15,0,0,10,14,0,8,12,0,9,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62108162108)] ?_
  decide +kernel

theorem step140627 : Forces 17 181 17 [1,3,0,15,0,10,14,0,8,12,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step140628 : Forces 17 181 17 [1,3,16,15,0,10,14,0,8,12,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step163999 : Forces 17 181 18 [1,3,0,15,16,10,14,0,8,12,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164000 : Forces 17 181 18 [1,3,17,15,16,10,14,0,8,12,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164001 : Forces 17 181 18 [1,3,0,15,16,10,14,17,8,12,0,9,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 31 ?_
  decide +kernel

theorem step164002 : Forces 17 181 18 [1,3,0,15,16,10,14,0,8,12,17,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step164003 : Forces 17 181 18 [1,3,0,15,16,10,14,0,8,12,0,9,17,6,5,2] [] Required := by
  refine collision 4 6 11 13 26 ?_
  decide +kernel

theorem step140629 : Forces 17 181 17 [1,3,0,15,16,10,14,0,8,12,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step163999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164001⟩, True.intro⟩, True.intro⟩, step164002⟩, True.intro⟩, step164003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140630 : Forces 17 181 17 [1,3,0,15,0,10,14,16,8,12,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step140631 : Forces 17 181 17 [1,3,0,15,0,10,14,0,8,12,16,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x2141ac2a4a0e21061e314824418820c2),(2,p 0x10840529418c6)] ?_
  decide +kernel

theorem step140632 : Forces 17 181 17 [1,3,0,15,0,10,14,0,8,12,0,9,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x426ad43169325a0e290626394834618830c2),(4,p 0x426ad431692e5a0e290622394834618830c2),(12,p 0x3a6ad431692e520e250622394834518828c2),(8,p 0x3262d42d692a4a0e21061e294824418820c2),(4,p 0x325ad444841c314a1c318818c2),(2,p 0x16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step111329 : Forces 17 181 16 [1,3,0,15,0,10,14,0,8,12,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step140627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140628⟩, True.intro⟩, step140629⟩, True.intro⟩, True.intro⟩, step140630⟩, True.intro⟩, True.intro⟩, step140631⟩, True.intro⟩, step140632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140633 : Forces 17 181 17 [1,3,0,0,15,10,14,0,8,12,0,9,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step140634 : Forces 17 181 17 [1,3,16,0,15,10,14,0,8,12,0,9,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step164004 : Forces 17 181 18 [1,3,0,16,15,10,14,0,8,12,0,9,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b109ab50c5a4c96838a4184a0a34618830c2),(4,p 0x8506b109ab50c5a4b96838a418420a34618830c2),(12,p 0x8506b0e9ab50c5a4b948389418420a34518828c2),(8,p 0x426b5864c5a85ad254941c420c24418820c2),(4,p 0x1ad6992d6a22420e1c318818c2),(2,p 0x1ad68b5ac42101c318818c2)] ?_
  decide +kernel

theorem step164005 : Forces 17 181 18 [1,3,17,16,15,10,14,0,8,12,0,9,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step164006 : Forces 17 181 18 [1,3,0,16,15,10,14,17,8,12,0,9,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step174520 : Forces 17 181 19 [1,3,0,16,15,10,14,0,8,12,17,9,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174521 : Forces 17 181 19 [1,3,18,16,15,10,14,0,8,12,17,9,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 38 ?_
  decide +kernel

theorem step174522 : Forces 17 181 19 [1,3,0,16,15,10,14,18,8,12,17,9,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step174523 : Forces 17 181 19 [1,3,0,16,15,10,14,0,8,12,17,9,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step164007 : Forces 17 181 18 [1,3,0,16,15,10,14,0,8,12,17,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step174520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164008 : Forces 17 181 18 [1,3,0,16,15,10,14,0,8,12,0,9,17,6,5,2] [] Required := by
  refine collision 4 7 11 16 39 ?_
  decide +kernel

theorem step140635 : Forces 17 181 17 [1,3,0,16,15,10,14,0,8,12,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step164004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164006⟩, True.intro⟩, True.intro⟩, step164007⟩, True.intro⟩, step164008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140636 : Forces 17 181 17 [1,3,0,0,15,10,14,16,8,12,0,9,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step140637 : Forces 17 181 17 [1,3,0,0,15,10,14,0,8,12,16,9,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step140638 : Forces 17 181 17 [1,3,0,0,15,10,14,0,8,12,0,9,16,6,5,2] [] Required := by
  refine collision 4 6 11 13 25 ?_
  decide +kernel

theorem step111330 : Forces 17 181 16 [1,3,0,0,15,10,14,0,8,12,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step140633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140634⟩, step140635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140636⟩, True.intro⟩, True.intro⟩, step140637⟩, True.intro⟩, step140638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111331 : Forces 17 181 16 [1,3,0,0,0,10,14,15,8,12,0,9,0,6,5,2] [] Required := by
  refine priced 8 [(1,p 0x42835864c5a862d23cd24418820c2),(2,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step111332 : Forces 17 181 16 [1,3,0,0,0,10,14,0,8,12,15,9,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step111333 : Forces 17 181 16 [1,3,0,0,0,10,14,0,8,12,0,9,15,6,5,2] [] Required := by
  refine collision 5 7 11 13 24 ?_
  decide +kernel

theorem step89318 : Forces 17 181 15 [1,3,0,0,0,10,14,0,8,12,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step111327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111328⟩, step111329⟩, step111330⟩, True.intro⟩, True.intro⟩, step111331⟩, True.intro⟩, True.intro⟩, step111332⟩, True.intro⟩, step111333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89319 : Forces 17 181 15 [1,3,0,0,0,10,0,14,8,12,0,9,0,6,5,2] [] Required := by
  refine priced 9996 [(377,p 0x42835884d5a862d231682a51cc4cf34618830c2),(189,p 0x4283586cc5a862d22d682a49cc44f2c518828c2),(377,p 0x4283586cc5a862d22d682a49cc3cd2c418820c2),(283,p 0xb5ac39ce2c91c318818c2),(283,p 0x16b58739c59218c6)] ?_
  decide +kernel

theorem step89320 : Forces 17 181 15 [1,3,0,0,0,10,0,0,8,12,14,9,0,6,5,2] [] Required := by
  refine priced 10005 [(667,p 0x42835841ab1cd50d6a4cae51cc4cf34618830c2),(666,p 0x2239ce2c91c318818c2),(667,p 0x739c2108)] ?_
  decide +kernel

theorem step89321 : Forces 17 181 15 [1,3,0,0,0,10,0,0,8,12,0,9,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71543 : Forces 17 181 14 [1,3,0,0,0,10,0,0,8,12,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step89314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89315⟩, step89316⟩, step89317⟩, True.intro⟩, step89318⟩, step89319⟩, True.intro⟩, True.intro⟩, step89320⟩, True.intro⟩, step89321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53159 : Forces 17 181 13 [1,3,0,0,0,10,0,0,8,12,0,9,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71543
  decide +kernel

theorem step53160 : Forces 17 181 13 [1,3,0,0,0,10,0,0,8,0,12,9,0,6,5,2] [] Required := by
  refine priced 9996 [(339,p 0x8506b0835674c524cae51cc4cf34618830c2),(169,p 0x8506b083566cc524caa49cc44f34618830c2),(339,p 0x8506b06b5664c524aa649cc3cd2c418820c2),(255,p 0x294a2239ce2c91c318818c2),(762,p 0x529444739c59218c6),(509,p 0x39ce)] ?_
  decide +kernel

theorem step53161 : Forces 17 181 13 [1,3,0,0,0,10,0,0,8,0,0,9,12,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x216cc524cae51cc4cf34618830c2),(4,p 0x216cc524bae51cc44f34618830c2),(12,p 0x1d6cc524baa49cc44f34518828c2),(8,p 0x1964b524aa641cc3cb24418820c2),(4,p 0x195ca5248a239cc3491c318818c2),(2,p 0x17294a2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step28785 : Forces 17 181 12 [1,3,0,0,0,10,0,0,8,0,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step53153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53154⟩, step53155⟩, step53156⟩, True.intro⟩, step53157⟩, step53158⟩, True.intro⟩, step53159⟩, step53160⟩, True.intro⟩, step53161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11907 : Forces 17 181 11 [1,3,0,0,0,10,0,0,8,0,0,9,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28785
  decide +kernel

theorem step11908 : Forces 17 181 11 [1,3,0,0,0,0,10,0,8,0,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x10a0d61d64c524b94839344f2c518828c2),(477,p 0x6b5a655294910840f2c91c318818c2),(476,p 0x5ca528318c)] ?_
  decide +kernel

theorem step11909 : Forces 17 181 11 [1,3,0,0,0,0,0,10,8,0,0,9,0,6,5,2] [] Required := by
  refine priced 9999 [(483,p 0x10a0d6216cc52462905d54cf34618830c2),(12,p 0x10a0d6216cc52462905d344f34518828c2),(25,p 0x10a0d61d6cc5245a9055344f34518828c2),(12,p 0x10a0d61d6cc5245a9055344d2c518828c2),(169,p 0x10a0d61964c5245a905533cd2c518828c2),(121,p 0x10a0d61964b52452905533cd2c418820c2),(96,p 0x109cd61964b52452904d134d24418820c2),(170,p 0x35ad32529444d2c91c318818c2),(90,p 0x35ad2e52943cd2c91c318818c2)] ?_
  decide +kernel

theorem step11910 : Forces 17 181 11 [1,3,0,0,0,0,0,0,8,10,0,9,0,6,5,2] [] Required := by
  refine priced 99 [(2,p 0x10a0d621396a1ab4995d544f34618830c2),(6,p 0x10a0d61b316a18b4975533cd2c518828c2),(2,p 0x109ed619316a18b4954d13cd24418820c2),(1,p 0x35ad16b5913cd2c91c318818c2),(6,p 0x2d6b2279a59218c6),(8,p 0x79a294a),(4,p 0x318c)] ?_
  decide +kernel

theorem step11911 : Forces 17 181 11 [1,3,0,0,0,0,0,0,8,0,10,9,0,6,5,2] [] Required := by
  refine priced 10004 [(476,p 0x10a0d6106acd98a4995d54cf34618830c2),(318,p 0x10a0d6106acc98a4975533cf2c518828c2),(158,p 0xb94a4913cf2c91c318818c2),(159,p 0x14a5113cf2c91c318818c2),(159,p 0x14a5113cd2c91c318818c2),(159,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step11912 : Forces 17 181 11 [1,3,0,0,0,0,0,0,8,0,0,9,10,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x42d98a4995d54cf34618830c2),(4,p 0x42d98a4975d544f34618830c2),(12,p 0x3ad98a49755344f34518828c2),(8,p 0x32c96a4954d13cb24418820c2),(4,p 0x32b94a49144f3491c318818c2),(2,p 0xb94a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step4023 : Forces 17 181 10 [1,3,0,0,0,0,0,0,8,0,0,9,0,6,5,2] [] Required := by
  refine splitGap ?_ step11903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11904⟩, step11905⟩, step11906⟩, step11907⟩, step11908⟩, step11909⟩, True.intro⟩, step11910⟩, step11911⟩, True.intro⟩, step11912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4024 : Forces 17 181 10 [1,3,0,0,0,0,0,0,8,0,0,0,9,6,5,2] [] Required := by
  refine priced 10001 [(418,p 0x10c2e9aa4975d54cf34618830c2),(58,p 0x10bad98a49755344f34518828c2),(231,p 0x10b6c96a4975533cd2c518828c2),(122,p 0xeb2b96a4954d33cd24418820c2),(20,p 0xdb2b96a4954cf3cb24418820c2),(160,p 0xdb2b96a4934cf3cb24418820c2),(20,p 0xcb2b96a4934cf3cb1c318818c2),(6,p 0xcb2b94a4934cf3cb1c318818c2),(19,p 0xcb2b94a49344f34b1c318818c2),(26,p 0xcaeb94a49144f3491c318818c2),(19,p 0xcaeb94a4913cf3491c318818c2),(81,p 0x32b94a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step4025 : Forces 17 181 10 [1,3,0,0,0,0,0,0,0,8,0,0,0,6,5,2] [9] Required := by
  refine priced 282 [(4,p 0x430c26ad46595d54cf34618830c2),(4,p 0x430c26ad46575d544f34618830c2),(12,p 0x430ba6ad465755344f34518828c2),(8,p 0x42db262d45d54d13cb24418820c2),(4,p 0x36cb25ad455144f3491c318818c2),(2,p 0xdb25ad64d13cd2c91c318818c2)] ?_
  decide +kernel

theorem step4026 : Forces 17 181 10 [1,3,9,0,0,0,0,0,0,8,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 13 16 13 ?_
  decide +kernel

end Pure17L181
